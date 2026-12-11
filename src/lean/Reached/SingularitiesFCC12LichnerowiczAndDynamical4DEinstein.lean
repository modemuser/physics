import Mathlib
import Physics.SpaceTime.E12ParityAndS1WaveBridge
import Physics.SpaceTime.Core
import Reached.DiscreteMaxwellFCC
import Reached.CoulombAndPeierls
import Reached.NewtonAndRedshift
import Reached.QuantumMotionAndTunnelling
import Reached.Photon
import Reached.SchwarzschildAndEinstein
import Reached.HorizonInversionAndLatticeTurnaround
import Reached.QuaternionicE1GravityAndHorizonWalk
import Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo
import Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

/-!
# Singularities Replaced on `FCC12` (`CRY-180`) and Dynamical `4D` Einstein Equations

**Records:** CRY-143, CRY-180, CRY-518
**Shows:**
- Proves the main results (fin2_cases, fin3_cases, fin4_cases, update4_same, update4_ne, riemann4_antisym, riemannDown4_antisym, riemannUp4_antisym) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/SingularitiesFCC12LichnerowiczAndDynamical4DEinstein, Reached/Static3DEinsteinLinearizedEIHAndFresnelDrag] is a top-down target specification (continuum GR/QFT/thermo.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Horizon Inversion And Lattice Turnaround, Reached/QuaternionicE1GravityAndHorizonWalk, Reached/SingularitiesFCC12LichnerowiczAndDynamical4DEinstein,.
**Rests on:** none (mathematics only)
-/

namespace Reached.SingularitiesFCC12LichnerowiczAndDynamical4DEinstein

open Matrix BigOperators Filter Topology
open scoped Matrix
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Reached.CoulombAndPeierls
open Reached.NewtonAndRedshift
open Reached.QuantumMotionAndTunnelling
open Reached.Photon
open Reached.HorizonInversionAndLatticeTurnaround
open Reached.QuaternionicE1GravityAndHorizonWalk
open Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo
open Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

/-! ## §0. Shared Public Helpers and Direct `4D` Riemann / Kretschmann Contractions -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp


/-- Update coordinate `i` of a `4D` point `x : Fin 4 -> alpha`. -/
def update4 {α : Type*} (x : Fin 4 → α) (i : Fin 4) (val : α) : Fin 4 → α :=
  fun j => if j = i then val else x j

private lemma update4_same {α : Type*} (x : Fin 4 → α) (i : Fin 4) (val : α) :
    update4 x i val i = val := by
  simp [update4]

private lemma update4_ne {α : Type*} (x : Fin 4 → α) {i j : Fin 4} (h : j ≠ i) (val : α) :
    update4 x i val j = x j := by
  simp [update4, h]


/-- Full `4D` Riemann curvature tensor `R^rho_{sig mu nu}` directly from `gamma` and `dgamma`. -/
noncomputable def riemann4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (rho sig mu nu : Fin 4) : ℝ :=
  dgamma mu rho nu sig - dgamma nu rho mu sig +
    ∑ lam : Fin 4, (gamma rho mu lam * gamma lam nu sig - gamma rho nu lam * gamma lam mu sig)

/-- Fully covariant `4D` Riemann tensor `R_{a b mu nu} = sum_rho g_{a rho} R^rho_{b mu nu}`. -/
noncomputable def riemannDown4 (g : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (a b mu nu : Fin 4) : ℝ :=
  ∑ rho : Fin 4, g a rho * riemann4 gamma dgamma rho b mu nu

/-- Fully contravariant `4D` Riemann tensor `R^{a b c d}`. -/
noncomputable def riemannUp4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
    gInv b p * gInv c q * gInv d r * riemann4 gamma dgamma a p q r

/-- Full `256`-term `4D` Kretschmann curvature scalar `K = R_{a b c d} R^{a b c d}`. -/
noncomputable def kretschmann4 (g gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    riemannDown4 g gamma dgamma a b c d * riemannUp4 gInv gamma dgamma a b c d

private lemma riemann4_antisym (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (rho sig mu nu : Fin 4) :
    riemann4 gamma dgamma rho sig nu mu = -riemann4 gamma dgamma rho sig mu nu := by
  unfold riemann4
  have hs : (∑ lam : Fin 4, (gamma rho nu lam * gamma lam mu sig -
      gamma rho mu lam * gamma lam nu sig)) +
      (∑ lam : Fin 4, (gamma rho mu lam * gamma lam nu sig -
        gamma rho nu lam * gamma lam mu sig)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun lam _ => by ring
  linear_combination hs

private lemma riemannDown4_antisym (g : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (a b mu nu : Fin 4) :
    riemannDown4 g gamma dgamma a b nu mu = -riemannDown4 g gamma dgamma a b mu nu := by
  unfold riemannDown4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun rho _ => ?_
  rw [riemann4_antisym]
  ring

private lemma riemannUp4_antisym (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (_hgInv : ∀ i j : Fin 4, gInv i j = gInv j i) (a b c d : Fin 4) :
    riemannUp4 gInv gamma dgamma a b d c = -riemannUp4 gInv gamma dgamma a b c d := by
  unfold riemannUp4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [riemann4_antisym]
  ring

private lemma kretschmann4_eq_upper_tri (g gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hgInv : ∀ i j : Fin 4, gInv i j = gInv j i) :
    kretschmann4 g gInv gamma dgamma =
      2 * ∑ a : Fin 4, ∑ b : Fin 4,
        (riemannDown4 g gamma dgamma a b 0 1 * riemannUp4 gInv gamma dgamma a b 0 1 +
         riemannDown4 g gamma dgamma a b 0 2 * riemannUp4 gInv gamma dgamma a b 0 2 +
         riemannDown4 g gamma dgamma a b 0 3 * riemannUp4 gInv gamma dgamma a b 0 3 +
         riemannDown4 g gamma dgamma a b 1 2 * riemannUp4 gInv gamma dgamma a b 1 2 +
         riemannDown4 g gamma dgamma a b 1 3 * riemannUp4 gInv gamma dgamma a b 1 3 +
         riemannDown4 g gamma dgamma a b 2 3 * riemannUp4 gInv gamma dgamma a b 2 3) := by
  let Kterm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d =>
    riemannDown4 g gamma dgamma a b c d * riemannUp4 gInv gamma dgamma a b c d
  have hsym : ∀ a b c d, Kterm a b d c = Kterm a b c d := by
    intro a b c d
    dsimp only [Kterm]
    rw [riemannDown4_antisym, riemannUp4_antisym gInv gamma dgamma hgInv]
    ring
  have hdiag : ∀ a b c, Kterm a b c c = 0 := by
    intro a b c
    have hd : riemannDown4 g gamma dgamma a b c c = 0 := by
      have h := riemannDown4_antisym g gamma dgamma a b c c
      linarith
    dsimp only [Kterm]
    rw [hd, zero_mul]
  unfold kretschmann4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ c : Fin 4, ∑ d : Fin 4, Kterm a b c d) =
    2 * (Kterm a b 0 1 + Kterm a b 0 2 + Kterm a b 0 3 +
      Kterm a b 1 2 + Kterm a b 1 3 + Kterm a b 2 3)
  simp only [Fin.sum_univ_four, hdiag a b 0, hdiag a b 1, hdiag a b 2, hdiag a b 3,
    hsym a b 0 1, hsym a b 0 2, hsym a b 0 3, hsym a b 1 2, hsym a b 1 3, hsym a b 2 3]
  ring

/-! ## §1. `4D` Interior + Exterior Schwarzschild `K`, Regular `gPG4`, and Cycloid Collapse (`CRY-180`, BX §3.8.1) -/

/-- Schwarzschild metric factor `f(R) = 1 - 2 G M / R`. -/
noncomputable def fSchw (G M R : ℝ) : ℝ := 1 - 2 * G * M / R

/-- Radial derivative `f'(R) = 2 G M / R^2`. -/
noncomputable def fSchw' (G M R : ℝ) : ℝ := 2 * G * M / R ^ 2

/-- Second radial derivative `f''(R) = -4 G M / R^3`. -/
noncomputable def fSchw'' (G M R : ℝ) : ℝ := -(4 * G * M / R ^ 3)

/-- `4D` Schwarzschild metric in `(t, R, theta, phi)` coordinates (`x 1 = R`, `x 2 = theta`), valid
on both exterior `R > 2 G M` and interior `0 < R < 2 G M`. -/
noncomputable def gSchw4 (G M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gSphTD4 (fSchw G M (x 1)) (fSchw G M (x 1))⁻¹ (x 1) (x 2)

/-- Exact inverse of `gSchw4 G M x`. -/
noncomputable def gSchw4Inv (G M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gSphTD4Inv (fSchw G M (x 1)) (fSchw G M (x 1))⁻¹ (x 1) (x 2)

/-- Coordinate partial derivatives `d_mu (gSchw4 G M)_{alpha beta}`. -/
noncomputable def dgSchw4 (G M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let f := fSchw G M (x 1)
  let fp := fSchw' G M (x 1)
  let ar := fp / (2 * f)
  dgSphTD4 f f⁻¹ 0 ar 0 (-ar) (x 1) (x 2)

/-- Explicit Christoffel connection `gammaSchw4` of `4D` Schwarzschild on exterior and interior. -/
noncomputable def gammaSchw4 (G M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let f := fSchw G M (x 1)
  let fp := fSchw' G M (x 1)
  let ar := fp / (2 * f)
  gammaSphTD4 f f⁻¹ 0 ar 0 (-ar) (x 1) (x 2)

/-- Coordinate partial derivatives `dgammaSchw4` of `gammaSchw4` on exterior and interior. -/
noncomputable def dgammaSchw4 (G M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let f := fSchw G M (x 1)
  let fp := fSchw' G M (x 1)
  let fpp := fSchw'' G M (x 1)
  let ar := fp / (2 * f)
  let arr := (f * fpp - fp ^ 2) / (2 * f ^ 2)
  dgammaSphTD4 f f⁻¹ 0 ar 0 (-ar) 0 0 arr 0 0 (-arr) (x 1) (x 2)

private lemma fSchw_hasDerivAt {G M R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fSchw G M) (fSchw' G M R) R := by
  have hid : HasDerivAt (fun r : ℝ => r) 1 R := hasDerivAt_id' R
  have hdiv : HasDerivAt (fun r : ℝ => 2 * G * M / r) (-(2 * G * M) / R ^ 2) R := by
    have h := (hasDerivAt_const R (2 * G * M)).fun_div hid hR
    refine h.congr_deriv ?_
    ring
  have hsub : HasDerivAt (fSchw G M) (-(-(2 * G * M) / R ^ 2)) R := hdiv.const_sub 1
  refine hsub.congr_deriv ?_
  unfold fSchw'
  ring

private lemma fSchw'_hasDerivAt {G M R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fSchw' G M) (fSchw'' G M R) R := by
  have hpow : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
    simpa using (hasDerivAt_id' R).fun_pow 2
  have hdiv := (hasDerivAt_const R (2 * G * M)).fun_div hpow (pow_ne_zero 2 hR)
  refine hdiv.congr_deriv ?_
  unfold fSchw''
  field_simp [hR]
  try ring

private lemma fSchw_inv_hasDerivAt {G M R : ℝ} (hR : R ≠ 0) (hf : fSchw G M R ≠ 0) :
    HasDerivAt (fun r => (fSchw G M r)⁻¹) (-(fSchw' G M R / fSchw G M R ^ 2)) R := by
  have h1 := (fSchw_hasDerivAt (G := G) (M := M) hR).inv hf
  refine h1.congr_deriv ?_
  ring

private lemma gSchw4_mul_inv {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    gSchw4 G M x * gSchw4Inv G M x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gSchw4, gSchw4Inv, gSphTD4, gSphTD4Inv, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, Matrix.one_apply] <;>
    (simp; try field_simp [hx1, hf, hs])

private lemma koszul4_gSchw4_eq {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (lam mu nu : Fin 4) :
    koszul4 (gSchw4Inv G M x) (dgSchw4 G M x) lam mu nu = gammaSchw4 G M x lam mu nu := by
  have hinv : (fSchw G M (x 1))⁻¹ ≠ 0 := inv_ne_zero hf
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [koszul4, Fin.sum_univ_four, gSchw4Inv, dgSchw4, gammaSchw4,
      gSphTD4Inv, dgSphTD4, gammaSphTD4] <;>
    try field_simp [hx1, hf, hinv, hs]

private lemma dgSchw4_hasDerivAt {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (mu a b : Fin 4) :
    HasDerivAt (fun s => gSchw4 G M (update4 x mu s) a b) (dgSchw4 G M x mu a b) (x mu) := by
  have h0 : HasDerivAt (fSchw G M) (fSchw' G M (x 1)) (x 1) := fSchw_hasDerivAt hx1
  have hi0 : HasDerivAt (fun r => (fSchw G M r)⁻¹)
      (-(fSchw' G M (x 1) / fSchw G M (x 1) ^ 2)) (x 1) := fSchw_inv_hasDerivAt hx1 hf
  have h0_dg : HasDerivAt (fun s => -fSchw G M s)
      (-(2 * (fSchw' G M (x 1) / (2 * fSchw G M (x 1))) * fSchw G M (x 1))) (x 1) := by
    refine h0.neg.congr_deriv ?_
    field_simp [hf]
  have hi0_dg : HasDerivAt (fun s => (fSchw G M s)⁻¹)
      (-(2 * (fSchw' G M (x 1) / (2 * fSchw G M (x 1))) * (fSchw G M (x 1))⁻¹)) (x 1) := by
    refine hi0.congr_deriv ?_
    field_simp [hf]
  have hr2_dg : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x 1) (x 1) := by
    refine ((hasDerivAt_id' (x 1)).fun_pow 2).congr_deriv ?_
    ring
  have hr2s2_dg : HasDerivAt (fun s : ℝ => s ^ 2 * Real.sin (x 2) ^ 2)
      (2 * x 1 * Real.sin (x 2) ^ 2) (x 1) := by
    refine (((hasDerivAt_id' (x 1)).fun_pow 2).mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_
    ring
  have htheta_dg : HasDerivAt (fun s : ℝ => x 1 ^ 2 * Real.sin s ^ 2)
      (2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
      refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_
      ring
    refine ((hasDerivAt_const (x 2) (x 1 ^ 2)).mul hs2).congr_deriv ?_
    ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
    simp [gSchw4, dgSchw4, gSphTD4, dgSphTD4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | exact h0_dg
      | exact hi0_dg
      | exact hr2_dg
      | exact hr2s2_dg
      | exact htheta_dg

private lemma dgammaSchw4_hasDerivAt {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) (p lam a b : Fin 4) :
    HasDerivAt (fun s => gammaSchw4 G M (update4 x p s) lam a b)
      (dgammaSchw4 G M x p lam a b) (x p) := by
  have h0 : HasDerivAt (fSchw G M) (fSchw' G M (x 1)) (x 1) := fSchw_hasDerivAt hx1
  have h1 : HasDerivAt (fSchw' G M) (fSchw'' G M (x 1)) (x 1) := fSchw'_hasDerivAt hx1
  have har : HasDerivAt (fun r => fSchw' G M r / (2 * fSchw G M r))
      ((fSchw G M (x 1) * fSchw'' G M (x 1) - fSchw' G M (x 1) ^ 2) /
        (2 * fSchw G M (x 1) ^ 2)) (x 1) := by
    have hd := h1.fun_div (h0.const_mul 2) (mul_ne_zero two_ne_zero hf)
    refine hd.congr_deriv ?_
    field_simp [hf]
  have har_neg : HasDerivAt (fun r => -(fSchw' G M r / (2 * fSchw G M r)))
      (-((fSchw G M (x 1) * fSchw'' G M (x 1) - fSchw' G M (x 1) ^ 2) /
        (2 * fSchw G M (x 1) ^ 2))) (x 1) := har.neg
  have h_100 : HasDerivAt (fun r => fSchw' G M r / (2 * fSchw G M r) * fSchw G M r * fSchw G M r)
      (fSchw G M (x 1) * fSchw G M (x 1) *
        ((fSchw G M (x 1) * fSchw'' G M (x 1) - fSchw' G M (x 1) ^ 2) /
          (2 * fSchw G M (x 1) ^ 2) +
        2 * (fSchw' G M (x 1) / (2 * fSchw G M (x 1))) *
          (fSchw' G M (x 1) / (2 * fSchw G M (x 1)) +
            fSchw' G M (x 1) / (2 * fSchw G M (x 1))))) (x 1) := by
    have heq : (fun r => fSchw' G M r / (2 * fSchw G M r) * fSchw G M r * fSchw G M r) =
        fun r => (1 / 2 : ℝ) * fSchw G M r * fSchw' G M r := by
      ext r; by_cases hfr : fSchw G M r = 0
      · simp [hfr]
      · field_simp [hfr]
    have hd : HasDerivAt (fun r => (1 / 2 : ℝ) * fSchw G M r * fSchw' G M r)
        ((1 / 2 : ℝ) * (fSchw' G M (x 1) ^ 2 + fSchw G M (x 1) * fSchw'' G M (x 1))) (x 1) := by
      refine ((h0.const_mul (1 / 2 : ℝ)).mul h1).congr_deriv ?_
      ring
    rw [heq]
    refine hd.congr_deriv ?_
    field_simp [hf]
    ring
  have h_122 : HasDerivAt (fun s => -(s * fSchw G M s))
      ((-(2 * (fSchw' G M (x 1) / (2 * fSchw G M (x 1))) * x 1) - 1) * fSchw G M (x 1)) (x 1) := by
    refine ((hasDerivAt_id' (x 1)).mul h0).neg.congr_deriv ?_
    field_simp [hf]
    try ring
  have h_133 : HasDerivAt (fun s => -(s * Real.sin (x 2) ^ 2 * fSchw G M s))
      ((-(2 * (fSchw' G M (x 1) / (2 * fSchw G M (x 1))) * x 1) - 1) *
        Real.sin (x 2) ^ 2 * fSchw G M (x 1)) (x 1) := by
    have heq : (fun s => -(s * Real.sin (x 2) ^ 2 * fSchw G M s)) =
        fun s => -Real.sin (x 2) ^ 2 * (s * fSchw G M s) := by ext s; ring
    rw [heq]
    refine (((hasDerivAt_id' (x 1)).mul h0).const_mul (-Real.sin (x 2) ^ 2)).congr_deriv ?_
    field_simp [hf]
    try ring
  have hinv_r : HasDerivAt (fun s : ℝ => s⁻¹) (-(x 1 ^ 2)⁻¹) (x 1) := by
    have hd := (hasDerivAt_const (x 1) (1 : ℝ)).fun_div (hasDerivAt_id' (x 1)) hx1
    have heq : (fun s : ℝ => s⁻¹) = fun s : ℝ => 1 / s := by ext s; rw [one_div]
    rw [heq]
    refine hd.congr_deriv ?_
    ring
  have hs2_11 : HasDerivAt (fun s => -(x 1 * Real.sin s ^ 2 * fSchw G M (x 1)))
      (-(2 * x 1 * Real.sin (x 2) * Real.cos (x 2) * fSchw G M (x 1))) (x 2) := by
    have heq : (fun s => -(x 1 * Real.sin s ^ 2 * fSchw G M (x 1))) =
        fun s => (-x 1 * fSchw G M (x 1)) * Real.sin s ^ 2 := by ext s; ring
    have hs' : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
      refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_
      ring
    rw [heq]
    refine (hs'.const_mul (-x 1 * fSchw G M (x 1))).congr_deriv ?_
    ring
  have hsc : HasDerivAt (fun s => -(Real.sin s * Real.cos s))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    refine ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg.congr_deriv ?_
    ring
  have hcot : HasDerivAt (fun s => Real.cos s / Real.sin s) (-(Real.sin (x 2) ^ 2)⁻¹) (x 2) := by
    have hd := (Real.hasDerivAt_cos (x 2)).fun_div (Real.hasDerivAt_sin (x 2)) hs
    refine hd.congr_deriv ?_
    have htrig := Real.sin_sq_add_cos_sq (x 2)
    field_simp [hs]
    linarith
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
    simp [gammaSchw4, dgammaSchw4, gammaSphTD4, dgammaSphTD4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | exact har
      | exact har_neg
      | exact h_100
      | exact h_122
      | exact h_133
      | exact hinv_r
      | exact hs2_11
      | exact hsc
      | exact hcot

set_option maxHeartbeats 800000 in
private lemma ricci4_gSchw4_zero {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) (mu nu : Fin 4) :
    ricci4 (gammaSchw4 G M x) (dgammaSchw4 G M x) mu nu = 0 := by
  have hf_sub : x 1 - 2 * G * M ≠ 0 := by
    intro h; apply hf; unfold fSchw; field_simp [hx1]; linarith
  have hf_sub' : -(G * M * 2) + x 1 ≠ 0 := by intro h; apply hf_sub; linarith
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  fin_cases mu <;> fin_cases nu <;>
    simp only [ricci4, Fin.sum_univ_four, gammaSchw4, dgammaSchw4, gammaSphTD4, dgammaSphTD4,
      fSchw, fSchw', fSchw'', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.zero_apply] <;>
    simp <;>
    (try field_simp [hx1, hf_sub, hf_sub', hs]) <;>
    (try repeat rw [hcos]) <;>
    (try ring)

private lemma einstein4_gSchw4_zero {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) (mu nu : Fin 4) :
    einstein4 (gSchw4 G M x) (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) mu nu = 0 := by
  unfold einstein4 ricciScalar4
  simp only [Fin.sum_univ_four, ricci4_gSchw4_zero hx1 hf hs, mul_zero, add_zero, sub_zero]

private lemma gSchw4_riemannDown4_0101 {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) :
    riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 1 0 1 =
      -(2 * G * M / x 1 ^ 3) := by
  have hf_sub : x 1 - 2 * G * M ≠ 0 := by
    intro h; apply hf; unfold fSchw; field_simp [hx1]; linarith
  have hf_sub' : -(G * M * 2) + x 1 ≠ 0 := by intro h; apply hf_sub; linarith
  simp only [riemannDown4, riemann4, Fin.sum_univ_four, gSchw4, gammaSchw4, dgammaSchw4,
    gSphTD4, gammaSphTD4, dgammaSphTD4, fSchw, fSchw', fSchw'', Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, ↓reduceIte]
  field_simp [hx1, hf_sub, hf_sub']
  try ring

set_option maxHeartbeats 800000 in
private lemma gSchw4_kret_a0 {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    (∑ b : Fin 4,
      (riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 0 1 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 0 1 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 0 2 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 0 2 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 0 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 0 3 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 1 2 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 1 2 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 1 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 1 3 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 2 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 0 b 2 3)) =
      6 * G ^ 2 * M ^ 2 / x 1 ^ 6 := by
  have hf_sub : x 1 - 2 * G * M ≠ 0 := by
    intro h; apply hf; unfold fSchw; field_simp [hx1]; linarith
  have hf_sub' : -(G * M * 2) + x 1 ≠ 0 := by intro h; apply hf_sub; linarith
  simp only [Fin.sum_univ_four, riemannDown4, riemannUp4, riemann4,
    gSchw4, gSchw4Inv, gammaSchw4, dgammaSchw4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    fSchw, fSchw', fSchw'', Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.zero_apply]
  simp
  field_simp [hx1, hf_sub, hf_sub', hs]
  ring

set_option maxHeartbeats 800000 in
private lemma gSchw4_kret_a1 {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    (∑ b : Fin 4,
      (riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 0 1 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 0 1 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 0 2 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 0 2 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 0 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 0 3 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 1 2 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 1 2 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 1 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 1 3 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 2 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 1 b 2 3)) =
      6 * G ^ 2 * M ^ 2 / x 1 ^ 6 := by
  have hf_sub : x 1 - 2 * G * M ≠ 0 := by
    intro h; apply hf; unfold fSchw; field_simp [hx1]; linarith
  have hf_sub' : -(G * M * 2) + x 1 ≠ 0 := by intro h; apply hf_sub; linarith
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  simp only [Fin.sum_univ_four, riemannDown4, riemannUp4, riemann4,
    gSchw4, gSchw4Inv, gammaSchw4, dgammaSchw4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    fSchw, fSchw', fSchw'', Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.zero_apply]
  simp
  field_simp [hx1, hf_sub, hf_sub', hs]
  rw [hcos]
  ring

set_option maxHeartbeats 800000 in
private lemma gSchw4_kret_a2 {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    (∑ b : Fin 4,
      (riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 0 1 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 0 1 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 0 2 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 0 2 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 0 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 0 3 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 1 2 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 1 2 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 1 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 1 3 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 2 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 2 b 2 3)) =
      6 * G ^ 2 * M ^ 2 / x 1 ^ 6 := by
  have hf_sub : x 1 - 2 * G * M ≠ 0 := by
    intro h; apply hf; unfold fSchw; field_simp [hx1]; linarith
  have hf_sub' : -(G * M * 2) + x 1 ≠ 0 := by intro h; apply hf_sub; linarith
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  simp only [Fin.sum_univ_four, riemannDown4, riemannUp4, riemann4,
    gSchw4, gSchw4Inv, gammaSchw4, dgammaSchw4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    fSchw, fSchw', fSchw'', Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.zero_apply]
  simp
  field_simp [hx1, hf_sub, hf_sub', hs]
  rw [hcos]
  ring

set_option maxHeartbeats 800000 in
private lemma gSchw4_kret_a3 {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    (∑ b : Fin 4,
      (riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 0 1 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 0 1 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 0 2 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 0 2 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 0 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 0 3 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 1 2 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 1 2 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 1 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 1 3 +
       riemannDown4 (gSchw4 G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 2 3 *
        riemannUp4 (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) 3 b 2 3)) =
      6 * G ^ 2 * M ^ 2 / x 1 ^ 6 := by
  have hf_sub : x 1 - 2 * G * M ≠ 0 := by
    intro h; apply hf; unfold fSchw; field_simp [hx1]; linarith
  have hf_sub' : -(G * M * 2) + x 1 ≠ 0 := by intro h; apply hf_sub; linarith
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  simp only [Fin.sum_univ_four, riemannDown4, riemannUp4, riemann4,
    gSchw4, gSchw4Inv, gammaSchw4, dgammaSchw4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    fSchw, fSchw', fSchw'', Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.zero_apply]
  simp
  field_simp [hx1, hf_sub, hf_sub', hs]
  rw [hcos]
  ring

private lemma kretschmann4_gSchw4_eq {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hf : fSchw G M (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    kretschmann4 (gSchw4 G M x) (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) =
      48 * G ^ 2 * M ^ 2 / x 1 ^ 6 := by
  have hgInv : ∀ i j : Fin 4, gSchw4Inv G M x i j = gSchw4Inv G M x j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [gSchw4Inv, gSphTD4Inv, h, Ne.symm h]
  rw [kretschmann4_eq_upper_tri _ _ _ _ hgInv, Fin.sum_univ_four]
  rw [gSchw4_kret_a0 hx1 hf hs, gSchw4_kret_a1 hx1 hf hs,
    gSchw4_kret_a2 hx1 hf hs, gSchw4_kret_a3 hx1 hf hs]
  ring

/-- Painleve-Gullstrand radial infall speed `v(R) = sqrt(2 G M / R)`. -/
noncomputable def vPG (G M R : ℝ) : ℝ := Real.sqrt (2 * G * M / R)

/-- Radial derivative `v'(R) = -v(R) / (2 R)`. -/
noncomputable def vpPG (G M R : ℝ) : ℝ := -(vPG G M R) / (2 * R)

/-- Second radial derivative `v''(R) = 3 v(R) / (4 R^2)`. -/
noncomputable def vppPG (G M R : ℝ) : ℝ := 3 * vPG G M R / (4 * R ^ 2)

/-- Horizon-regular `4D` Painleve-Gullstrand metric in `(T, R, theta, phi)` coordinates (`x 1 = R`,
`x 2 = theta`). Valid smoothly across `R > 2 G M`, `R = 2 G M`, and `0 < R < 2 G M`. -/
noncomputable def gPG4 (G M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let v := vPG G M (x 1)
  let R := x 1
  let s := Real.sin (x 2)
  !![-(1 - v ^ 2), v, 0, 0;
     v, 1, 0, 0;
     0, 0, R ^ 2, 0;
     0, 0, 0, R ^ 2 * s ^ 2]

/-- Exact inverse of `gPG4 G M x` across the horizon `R = 2 G M` and interior `0 < R < 2 G M`. -/
noncomputable def gPG4Inv (G M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let v := vPG G M (x 1)
  let R := x 1
  let s := Real.sin (x 2)
  !![-1, v, 0, 0;
     v, 1 - v ^ 2, 0, 0;
     0, 0, (R ^ 2)⁻¹, 0;
     0, 0, 0, (R ^ 2 * s ^ 2)⁻¹]

/-- Coordinate partial derivatives `d_mu (gPG4 G M)_{alpha beta}`. -/
noncomputable def dgPG4 (G M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 0
  | 1 =>
    let v := vPG G M (x 1)
    let vp := vpPG G M (x 1)
    let R := x 1
    let s := Real.sin (x 2)
    !![2 * v * vp, vp, 0, 0;
       vp, 0, 0, 0;
       0, 0, 2 * R, 0;
       0, 0, 0, 2 * R * s ^ 2]
  | 2 => Matrix.diagonal ![0, 0, 0, 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)]
  | 3 => 0

/-- Closed-form Christoffel symbols `gammaPG4` of the `4D` Painleve-Gullstrand metric. -/
noncomputable def gammaPG4 (G M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 =>
    let v := vPG G M (x 1)
    let vp := vpPG G M (x 1)
    let R := x 1
    let s := Real.sin (x 2)
    !![-(v ^ 2 * vp), -(v * vp), 0, 0;
       -(v * vp), -vp, 0, 0;
       0, 0, -(R * v), 0;
       0, 0, 0, -(R * v * s ^ 2)]
  | 1 =>
    let v := vPG G M (x 1)
    let vp := vpPG G M (x 1)
    let R := x 1
    let s := Real.sin (x 2)
    !![-(v * vp * (1 - v ^ 2)), v ^ 2 * vp, 0, 0;
       v ^ 2 * vp, v * vp, 0, 0;
       0, 0, -(R * (1 - v ^ 2)), 0;
       0, 0, 0, -(R * (1 - v ^ 2) * s ^ 2)]
  | 2 =>
    let R := x 1
    let s := Real.sin (x 2)
    let c := Real.cos (x 2)
    !![0, 0, 0, 0;
       0, 0, 1 / R, 0;
       0, 1 / R, 0, 0;
       0, 0, 0, -(s * c)]
  | 3 =>
    let R := x 1
    let s := Real.sin (x 2)
    let c := Real.cos (x 2)
    !![0, 0, 0, 0;
       0, 0, 0, 1 / R;
       0, 0, 0, c / s;
       0, 1 / R, c / s, 0]

/-- Coordinate partial derivatives `d_alpha (gammaPG4 G M)^lam_{mu nu}`. -/
noncomputable def dgammaPG4 (G M : ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 1, 0 =>
    let v := vPG G M (x 1)
    let vp := vpPG G M (x 1)
    let vpp := vppPG G M (x 1)
    let s := Real.sin (x 2)
    !![-(2 * v * vp ^ 2 + v ^ 2 * vpp), -(vp ^ 2 + v * vpp), 0, 0;
       -(vp ^ 2 + v * vpp), -vpp, 0, 0;
       0, 0, -(v + x 1 * vp), 0;
       0, 0, 0, -(v + x 1 * vp) * s ^ 2]
  | 1, 1 =>
    let v := vPG G M (x 1)
    let vp := vpPG G M (x 1)
    let vpp := vppPG G M (x 1)
    let s := Real.sin (x 2)
    !![-(vp ^ 2 * (1 - 3 * v ^ 2) + v * vpp * (1 - v ^ 2)),
       2 * v * vp ^ 2 + v ^ 2 * vpp, 0, 0;
       2 * v * vp ^ 2 + v ^ 2 * vpp, vp ^ 2 + v * vpp, 0, 0;
       0, 0, -(1 - v ^ 2) + 2 * x 1 * v * vp, 0;
       0, 0, 0, (-(1 - v ^ 2) + 2 * x 1 * v * vp) * s ^ 2]
  | 1, 2 => !![0, 0, 0, 0; 0, 0, -(1 / (x 1) ^ 2), 0; 0, -(1 / (x 1) ^ 2), 0, 0; 0, 0, 0, 0]
  | 1, 3 => !![0, 0, 0, 0; 0, 0, 0, -(1 / (x 1) ^ 2); 0, 0, 0, 0; 0, -(1 / (x 1) ^ 2), 0, 0]
  | 2, 0 =>
    let v := vPG G M (x 1)
    let R := x 1
    let s := Real.sin (x 2)
    let c := Real.cos (x 2)
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(2 * R * v * s * c)]
  | 2, 1 =>
    let v := vPG G M (x 1)
    let R := x 1
    let s := Real.sin (x 2)
    let c := Real.cos (x 2)
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(2 * R * (1 - v ^ 2) * s * c)]
  | 2, 2 =>
    let s := Real.sin (x 2)
    let c := Real.cos (x 2)
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, s ^ 2 - c ^ 2]
  | 2, 3 =>
    let s := Real.sin (x 2)
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(1 / s ^ 2); 0, 0, -(1 / s ^ 2), 0]
  | _, _ => 0

private lemma vPG_sq {G M R : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) :
    vPG G M R ^ 2 = 2 * G * M / R := by
  unfold vPG
  exact Real.sq_sqrt (by positivity)

private lemma vPG_pos {G M R : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) :
    0 < vPG G M R := by
  unfold vPG
  exact Real.sqrt_pos.2 (by positivity)

private lemma vPG_hasDerivAt {G M R : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) :
    HasDerivAt (vPG G M) (vpPG G M R) R := by
  have harg : HasDerivAt (fun r => 2 * G * M / r) (-(2 * G * M) / R ^ 2) R := by
    have hd := (hasDerivAt_const R (2 * G * M)).fun_div (hasDerivAt_id' R) hR.ne'
    refine hd.congr_deriv ?_
    ring
  have hnz : 2 * G * M / R ≠ 0 := by positivity
  have hsq := harg.sqrt hnz
  change HasDerivAt (vPG G M) (-(2 * G * M) / R ^ 2 / (2 * vPG G M R)) R at hsq
  refine hsq.congr_deriv ?_
  have hvpos := vPG_pos hG hM hR
  have hvsq := vPG_sq hG hM hR
  unfold vpPG
  have hnum : -(2 * G * M) / R ^ 2 = -(vPG G M R ^ 2) / R := by
    rw [hvsq]; field_simp [hR.ne']
  rw [hnum]
  field_simp [hR.ne', hvpos.ne']

private lemma vpPG_hasDerivAt {G M R : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) :
    HasDerivAt (vpPG G M) (vppPG G M R) R := by
  have hv := vPG_hasDerivAt hG hM hR
  have hv2r : HasDerivAt (fun r : ℝ => 2 * r) 2 R := by
    simpa using (hasDerivAt_id' R).const_mul 2
  have hd : HasDerivAt (fun r => -(vPG G M r) / (2 * r))
      (((-vpPG G M R) * (2 * R) - (-vPG G M R) * 2) / (2 * R) ^ 2) R :=
    (hv.neg).fun_div hv2r (mul_ne_zero two_ne_zero hR.ne')
  refine hd.congr_deriv ?_
  unfold vppPG vpPG
  field_simp [hR.ne']
  try ring

private lemma gPG4_mul_inv {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    gPG4 G M x * gPG4Inv G M x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gPG4, gPG4Inv, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Fin.sum_univ_four,
      Matrix.one_apply] <;>
    (simp; try field_simp [hx1, hs]; try ring)

private lemma koszul4_gPG4_eq {G M : ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) (lam mu nu : Fin 4) :
    koszul4 (gPG4Inv G M x) (dgPG4 G M x) lam mu nu = gammaPG4 G M x lam mu nu := by
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [koszul4, Fin.sum_univ_four, gPG4Inv, dgPG4, gammaPG4] <;>
    (try field_simp [hx1, hs]; try ring)

private lemma dgPG4_hasDerivAt {G M : ℝ} {x : Fin 4 → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hx1 : 0 < x 1) (mu a b : Fin 4) :
    HasDerivAt (fun s => gPG4 G M (update4 x mu s) a b) (dgPG4 G M x mu a b) (x mu) := by
  have hv := vPG_hasDerivAt hG hM hx1
  have hv2_g : HasDerivAt (fun s => vPG G M s ^ 2) (2 * vPG G M (x 1) * vpPG G M (x 1)) (x 1) := by
    refine (hv.fun_pow 2).congr_deriv ?_
    ring
  have hr2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x 1) (x 1) := by
    refine ((hasDerivAt_id' (x 1)).fun_pow 2).congr_deriv ?_
    ring
  have hr2s2 : HasDerivAt (fun s : ℝ => s ^ 2 * Real.sin (x 2) ^ 2)
      (2 * x 1 * Real.sin (x 2) ^ 2) (x 1) := by
    refine (((hasDerivAt_id' (x 1)).fun_pow 2).mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_
    ring
  have hth : HasDerivAt (fun s : ℝ => x 1 ^ 2 * Real.sin s ^ 2)
      (2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
      refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_
      ring
    refine ((hasDerivAt_const (x 2) (x 1 ^ 2)).mul hs2).congr_deriv ?_
    ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
    simp [gPG4, dgPG4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | exact hv2_g
      | exact hv
      | exact hr2
      | exact hr2s2
      | exact hth

private lemma dgammaPG4_hasDerivAt {G M : ℝ} {x : Fin 4 → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) (p lam a b : Fin 4) :
    HasDerivAt (fun s => gammaPG4 G M (update4 x p s) lam a b)
      (dgammaPG4 G M x p lam a b) (x p) := by
  have hv := vPG_hasDerivAt hG hM hx1
  have hvp := vpPG_hasDerivAt hG hM hx1
  have hv2 : HasDerivAt (fun r => vPG G M r ^ 2) (2 * vPG G M (x 1) * vpPG G M (x 1)) (x 1) := by
    refine (hv.fun_pow 2).congr_deriv ?_
    ring
  have hv1mv2 : HasDerivAt (fun r => 1 - vPG G M r ^ 2)
      (-(2 * vPG G M (x 1) * vpPG G M (x 1))) (x 1) :=
    hv2.const_sub 1
  have h_inv_r : HasDerivAt (fun s : ℝ => s⁻¹) (-(x 1 ^ 2)⁻¹) (x 1) := by
    have hd := (hasDerivAt_const (x 1) (1 : ℝ)).fun_div (hasDerivAt_id' (x 1)) hx1.ne'
    have heq : (fun s : ℝ => s⁻¹) = fun s : ℝ => 1 / s := by ext s; rw [one_div]
    rw [heq]
    refine hd.congr_deriv ?_
    ring
  have hcot : HasDerivAt (fun θ => Real.cos θ / Real.sin θ) (-(Real.sin (x 2) ^ 2)⁻¹) (x 2) := by
    have hd := (Real.hasDerivAt_cos (x 2)).fun_div (Real.hasDerivAt_sin (x 2)) hs
    refine hd.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq (x 2)
    field_simp [hs]
    linarith
  have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_
    ring
  have h_000 : HasDerivAt (fun r => -(vPG G M r ^ 2 * vpPG G M r)) _ (x 1) :=
    (hv2.mul hvp).neg
  have h_001 : HasDerivAt (fun r => -(vPG G M r * vpPG G M r)) _ (x 1) :=
    (hv.mul hvp).neg
  have h_011 : HasDerivAt (fun r => -vpPG G M r) (-vppPG G M (x 1)) (x 1) := hvp.neg
  have h_022 : HasDerivAt (fun r => -(r * vPG G M r)) _ (x 1) :=
    ((hasDerivAt_id' (x 1)).mul hv).neg
  have h_033 : HasDerivAt (fun r => -(r * vPG G M r * Real.sin (x 2) ^ 2)) _ (x 1) :=
    (((hasDerivAt_id' (x 1)).mul hv).mul_const (Real.sin (x 2) ^ 2)).neg
  have h_100 : HasDerivAt (fun r => -(vPG G M r * vpPG G M r * (1 - vPG G M r ^ 2))) _ (x 1) :=
    ((hv.mul hvp).mul hv1mv2).neg
  have h_101 : HasDerivAt (fun r => vPG G M r ^ 2 * vpPG G M r) _ (x 1) :=
    hv2.mul hvp
  have h_111 : HasDerivAt (fun r => vPG G M r * vpPG G M r) _ (x 1) :=
    hv.mul hvp
  have h_122 : HasDerivAt (fun r => -(r * (1 - vPG G M r ^ 2))) _ (x 1) :=
    ((hasDerivAt_id' (x 1)).mul hv1mv2).neg
  have h_133 : HasDerivAt (fun r => -(r * (1 - vPG G M r ^ 2) * Real.sin (x 2) ^ 2)) _ (x 1) :=
    (((hasDerivAt_id' (x 1)).mul hv1mv2).mul_const (Real.sin (x 2) ^ 2)).neg
  have h_203 : HasDerivAt (fun θ => -(x 1 * vPG G M (x 1) * Real.sin θ ^ 2)) _ (x 2) :=
    (hs2.const_mul (x 1 * vPG G M (x 1))).neg
  have h_213 : HasDerivAt (fun θ => -(x 1 * (1 - vPG G M (x 1) ^ 2) * Real.sin θ ^ 2)) _ (x 2) :=
    (hs2.const_mul (x 1 * (1 - vPG G M (x 1) ^ 2))).neg
  have h_223 : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ)) _ (x 2) :=
    ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
    simp [gammaPG4, dgammaPG4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | (refine h_000.congr_deriv ?_; ring)
      | (refine h_001.congr_deriv ?_; ring)
      | (refine h_011.congr_deriv ?_; ring)
      | (refine h_022.congr_deriv ?_; ring)
      | (refine h_033.congr_deriv ?_; ring)
      | (refine h_100.congr_deriv ?_; simp only [Pi.mul_apply]; ring)
      | (refine h_101.congr_deriv ?_; ring)
      | (refine h_111.congr_deriv ?_; ring)
      | (refine h_122.congr_deriv ?_; ring)
      | (refine h_133.congr_deriv ?_; ring)
      | (refine h_inv_r.congr_deriv ?_; ring)
      | (refine h_203.congr_deriv ?_; ring)
      | (refine h_213.congr_deriv ?_; ring)
      | (refine h_223.congr_deriv ?_; ring)
      | (refine hcot.congr_deriv ?_; ring)

private lemma gPG4_det_formula {G M : ℝ} (x : Fin 4 → ℝ) :
    (gPG4 G M x).det = -((x 1) ^ 4 * Real.sin (x 2) ^ 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h02 : gPG4 G M x 0 2 = 0 := rfl
  have h03 : gPG4 G M x 0 3 = 0 := rfl
  have hd0 : ((gPG4 G M x).submatrix Fin.succ (0 : Fin 4).succAbove).det =
      x 1 ^ 4 * Real.sin (x 2) ^ 2 := by
    rw [Matrix.det_fin_three]
    have hs0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
    have hs1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
    have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    have ha0 : (0 : Fin 4).succAbove 0 = (1 : Fin 4) := rfl
    have ha1 : (0 : Fin 4).succAbove 1 = (2 : Fin 4) := rfl
    have ha2 : (0 : Fin 4).succAbove 2 = (3 : Fin 4) := rfl
    simp only [Matrix.submatrix_apply, hs0, hs1, hs2, ha0, ha1, ha2, gPG4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hd1 : ((gPG4 G M x).submatrix Fin.succ (1 : Fin 4).succAbove).det =
      vPG G M (x 1) * x 1 ^ 4 * Real.sin (x 2) ^ 2 := by
    rw [Matrix.det_fin_three]
    have hs0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
    have hs1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
    have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    have ha0 : (1 : Fin 4).succAbove 0 = (0 : Fin 4) := rfl
    have ha1 : (1 : Fin 4).succAbove 1 = (2 : Fin 4) := rfl
    have ha2 : (1 : Fin 4).succAbove 2 = (3 : Fin 4) := rfl
    simp only [Matrix.submatrix_apply, hs0, hs1, hs2, ha0, ha1, ha2, gPG4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [h02, h03, hd0, hd1]
  have g00 : gPG4 G M x 0 0 = -(1 - vPG G M (x 1) ^ 2) := rfl
  have g01 : gPG4 G M x 0 1 = vPG G M (x 1) := rfl
  rw [g00, g01]
  norm_num
  ring

set_option maxHeartbeats 800000 in
private lemma ricci4_gPG4_zero {G M : ℝ} {x : Fin 4 → ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) (mu nu : Fin 4) :
    ricci4 (gammaPG4 G M x) (dgammaPG4 G M x) mu nu = 0 := by
  have hvsq : vPG G M (x 1) ^ 2 = 2 * G * M / x 1 := vPG_sq _hG _hM hx1
  have hvp : vpPG G M (x 1) = -vPG G M (x 1) / (2 * x 1) := rfl
  have hvpp : vppPG G M (x 1) = 3 * vPG G M (x 1) / (4 * x 1 ^ 2) := rfl
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  fin_cases mu <;> fin_cases nu <;>
    simp only [ricci4, Fin.sum_univ_four, gammaPG4, dgammaPG4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply] <;>
    (try simp) <;>
    (try simp only [hvp, hvpp]) <;>
    (try field_simp [hx1.ne', hs]) <;>
    (try rw [hvsq]) <;>
    (try field_simp [hx1.ne', hs]) <;>
    (try rw [hcos]) <;>
    (try ring)

private lemma einstein4_gPG4_zero {G M : ℝ} {x : Fin 4 → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) (mu nu : Fin 4) :
    einstein4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) mu nu = 0 := by
  unfold einstein4 ricciScalar4
  simp only [Fin.sum_univ_four, ricci4_gPG4_zero hG hM hx1 hs, mul_zero, add_zero, sub_zero]

set_option maxHeartbeats 800000 in
private lemma gPG4_kret_a0 {G M : ℝ} {x : Fin 4 → ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) :
    (∑ b : Fin 4,
      (riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 0 1 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 0 1 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 0 2 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 0 2 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 0 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 0 3 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 1 2 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 1 2 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 1 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 1 3 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 2 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 0 b 2 3)) =
      (3 / 2 : ℝ) * vPG G M (x 1) ^ 4 / x 1 ^ 4 := by
  have hvp : vpPG G M (x 1) = -vPG G M (x 1) / (2 * x 1) := rfl
  have hvpp : vppPG G M (x 1) = 3 * vPG G M (x 1) / (4 * x 1 ^ 2) := rfl
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  simp only [Fin.sum_univ_four, riemannDown4, riemannUp4, riemann4,
    gPG4, gPG4Inv, gammaPG4, dgammaPG4, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.zero_apply]
  simp
  simp only [hvp, hvpp]
  field_simp [hx1.ne', hs]
  rw [hcos]
  ring

set_option maxHeartbeats 800000 in
private lemma gPG4_kret_a1 {G M : ℝ} {x : Fin 4 → ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) :
    (∑ b : Fin 4,
      (riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 0 1 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 0 1 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 0 2 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 0 2 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 0 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 0 3 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 1 2 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 1 2 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 1 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 1 3 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 2 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 1 b 2 3)) =
      (3 / 2 : ℝ) * vPG G M (x 1) ^ 4 / x 1 ^ 4 := by
  have hvp : vpPG G M (x 1) = -vPG G M (x 1) / (2 * x 1) := rfl
  have hvpp : vppPG G M (x 1) = 3 * vPG G M (x 1) / (4 * x 1 ^ 2) := rfl
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  simp only [Fin.sum_univ_four, riemannDown4, riemannUp4, riemann4,
    gPG4, gPG4Inv, gammaPG4, dgammaPG4, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.zero_apply]
  simp
  simp only [hvp, hvpp]
  field_simp [hx1.ne', hs]
  rw [hcos]
  ring

set_option maxHeartbeats 800000 in
private lemma gPG4_kret_a2 {G M : ℝ} {x : Fin 4 → ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) :
    (∑ b : Fin 4,
      (riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 0 1 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 0 1 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 0 2 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 0 2 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 0 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 0 3 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 1 2 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 1 2 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 1 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 1 3 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 2 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 2 b 2 3)) =
      (3 / 2 : ℝ) * vPG G M (x 1) ^ 4 / x 1 ^ 4 := by
  have hvp : vpPG G M (x 1) = -vPG G M (x 1) / (2 * x 1) := rfl
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  simp only [Fin.sum_univ_four, riemannDown4, riemannUp4, riemann4,
    gPG4, gPG4Inv, gammaPG4, dgammaPG4, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.zero_apply]
  simp
  simp only [hvp]
  field_simp [hx1.ne', hs]
  rw [hcos]
  ring

set_option maxHeartbeats 800000 in
private lemma gPG4_kret_a3 {G M : ℝ} {x : Fin 4 → ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) :
    (∑ b : Fin 4,
      (riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 0 1 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 0 1 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 0 2 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 0 2 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 0 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 0 3 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 1 2 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 1 2 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 1 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 1 3 +
       riemannDown4 (gPG4 G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 2 3 *
        riemannUp4 (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) 3 b 2 3)) =
      (3 / 2 : ℝ) * vPG G M (x 1) ^ 4 / x 1 ^ 4 := by
  have hvp : vpPG G M (x 1) = -vPG G M (x 1) / (2 * x 1) := rfl
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  simp only [Fin.sum_univ_four, riemannDown4, riemannUp4, riemann4,
    gPG4, gPG4Inv, gammaPG4, dgammaPG4, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.zero_apply]
  simp
  simp only [hvp]
  field_simp [hx1.ne', hs]
  rw [hcos]
  ring

private lemma kretschmann4_gPG4_eq {G M : ℝ} {x : Fin 4 → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) :
    kretschmann4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) =
      48 * G ^ 2 * M ^ 2 / x 1 ^ 6 := by
  have hgInv : ∀ i j : Fin 4, gPG4Inv G M x i j = gPG4Inv G M x j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [gPG4Inv]
  rw [kretschmann4_eq_upper_tri _ _ _ _ hgInv, Fin.sum_univ_four]
  rw [gPG4_kret_a0 hG hM hx1 hs, gPG4_kret_a1 hG hM hx1 hs,
    gPG4_kret_a2 hG hM hx1 hs, gPG4_kret_a3 hG hM hx1 hs]
  have hvsq := vPG_sq hG hM hx1
  have hv4 : vPG G M (x 1) ^ 4 = (2 * G * M / x 1) ^ 2 := by
    rw [show vPG G M (x 1) ^ 4 = (vPG G M (x 1) ^ 2) ^ 2 by ring, hvsq]
  calc 2 * ((3 / 2 : ℝ) * vPG G M (x 1) ^ 4 / x 1 ^ 4 +
        (3 / 2 : ℝ) * vPG G M (x 1) ^ 4 / x 1 ^ 4 +
        (3 / 2 : ℝ) * vPG G M (x 1) ^ 4 / x 1 ^ 4 +
        (3 / 2 : ℝ) * vPG G M (x 1) ^ 4 / x 1 ^ 4)
      = 12 * vPG G M (x 1) ^ 4 / x 1 ^ 4 := by ring
    _ = 12 * (2 * G * M / x 1) ^ 2 / x 1 ^ 4 := by rw [hv4]
    _ = 48 * G ^ 2 * M ^ 2 / x 1 ^ 6 := by field_simp [hx1.ne']; ring

/-- Cycloid areal radius `R(eta) = (R_0 / 2) (1 + cos eta)` for radial dust free-fall from rest at `R_0`. -/
noncomputable def R_cycloid (R0 eta : ℝ) : ℝ := (R0 / 2) * (1 + Real.cos eta)

/-- Cycloid proper time `tau(eta) = (R_0^{3/2} / sqrt(8 G M)) (eta + sin eta)`. -/
noncomputable def tau_cycloid (G M R0 eta : ℝ) : ℝ :=
  (R0 * Real.sqrt R0 / Real.sqrt (8 * G * M)) * (eta + Real.sin eta)

/-- Exact finite Schwarzschild proper free-fall time from `R_0` at rest to `R = 0`:
`tau_fall = (pi / 2) R_0^{3/2} / sqrt(2 G M)`. -/
noncomputable def tau_fall (G M R0 : ℝ) : ℝ :=
  (Real.pi / 2) * (R0 * Real.sqrt R0) / Real.sqrt (2 * G * M)

private lemma cycloid_infall_laws {G M R0 : ℝ} (hG : 0 < G) (hM : 0 < M) (hR0 : 0 < R0) :
    R_cycloid R0 0 = R0 ∧
    R_cycloid R0 Real.pi = 0 ∧
    tau_cycloid G M R0 0 = 0 ∧
    tau_cycloid G M R0 Real.pi = tau_fall G M R0 ∧
    0 < tau_fall G M R0 ∧
    ∀ eta : ℝ,
      HasDerivAt (R_cycloid R0) (-(R0 / 2) * Real.sin eta) eta ∧
      HasDerivAt (tau_cycloid G M R0)
        ((R0 * Real.sqrt R0 / Real.sqrt (8 * G * M)) * (1 + Real.cos eta)) eta ∧
      (0 < eta → eta < Real.pi →
        0 < R_cycloid R0 eta ∧
        (-(R0 / 2) * Real.sin eta) ^ 2 /
          ((R0 * Real.sqrt R0 / Real.sqrt (8 * G * M)) * (1 + Real.cos eta)) ^ 2 =
          2 * G * M / R_cycloid R0 eta - 2 * G * M / R0) := by
  have hsqrt8 : Real.sqrt (8 * G * M) = 2 * Real.sqrt (2 * G * M) := by
    rw [show (8 * G * M : ℝ) = 4 * (2 * G * M) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have hR_at0 : R_cycloid R0 0 = R0 := by simp [R_cycloid]; ring
  have hR_atPi : R_cycloid R0 Real.pi = 0 := by simp [R_cycloid]
  have htau_at0 : tau_cycloid G M R0 0 = 0 := by simp [tau_cycloid]
  have htau_atPi : tau_cycloid G M R0 Real.pi = tau_fall G M R0 := by
    simp [tau_cycloid, tau_fall, hsqrt8]
    ring
  have htf_pos : 0 < tau_fall G M R0 := by
    unfold tau_fall
    positivity
  refine ⟨hR_at0, hR_atPi, htau_at0, htau_atPi, htf_pos, fun eta => ⟨?_, ?_, fun h0 hpi => ?_⟩⟩
  · have hd := ((hasDerivAt_const eta (1 : ℝ)).add (Real.hasDerivAt_cos eta)).const_mul (R0 / 2)
    refine hd.congr_deriv ?_
    ring
  · exact ((hasDerivAt_id' eta).add (Real.hasDerivAt_sin eta)).const_mul _
  · have hcos_lt : -1 < Real.cos eta := by
      have hc : Real.cos Real.pi < Real.cos eta :=
        Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
      simpa using hc
    have h1cos : 0 < 1 + Real.cos eta := by linarith
    have hRpos : 0 < R_cycloid R0 eta := by
      unfold R_cycloid; positivity
    refine ⟨hRpos, ?_⟩
    have hsc : Real.sin eta ^ 2 = (1 - Real.cos eta) * (1 + Real.cos eta) := by
      linarith [Real.sin_sq_add_cos_sq eta]
    have hsqR : Real.sqrt R0 ^ 2 = R0 := Real.sq_sqrt hR0.le
    have hsq8 : Real.sqrt (8 * G * M) ^ 2 = 8 * G * M := Real.sq_sqrt (by positivity)
    have hden_ne : ((R0 * Real.sqrt R0 / Real.sqrt (8 * G * M)) * (1 + Real.cos eta)) ≠ 0 := by
      positivity
    unfold R_cycloid
    calc (-(R0 / 2) * Real.sin eta) ^ 2 /
          ((R0 * Real.sqrt R0 / Real.sqrt (8 * G * M)) * (1 + Real.cos eta)) ^ 2
        = ((R0 ^ 2 / 4) * Real.sin eta ^ 2) /
            ((R0 ^ 2 * Real.sqrt R0 ^ 2 / Real.sqrt (8 * G * M) ^ 2) * (1 + Real.cos eta) ^ 2) := by
          ring
      _ = ((R0 ^ 2 / 4) * ((1 - Real.cos eta) * (1 + Real.cos eta))) /
            ((R0 ^ 3 / (8 * G * M)) * (1 + Real.cos eta) ^ 2) := by
          rw [hsc, hsqR, hsq8]; ring
      _ = 2 * G * M / ((R0 / 2) * (1 + Real.cos eta)) - 2 * G * M / R0 := by
          field_simp [hR0.ne', h1cos.ne', hG.ne', hM.ne']
          ring

/-! ## §2. Inhomogeneous Unitary Cayley `H_PG` Walk Across `r = 0`, `P_WH`, Bloch Symbol, & `WAL-125` vs `WAL-091` (`CRY-180`, BX §3.8.2) -/

/-- One discrete Cayley unitary time step `psi_{t+1} = U_Cayley(dt, H_PG v) psi_t`. -/
noncomputable def psiPGStep {N : ℕ} (dt : ℝ) (v : Fin N → ℝ)
    (ψ : Fin N × Fin 2 → ℂ) : Fin N × Fin 2 → ℂ :=
  U_Cayley dt (H_PG v) *ᵥ ψ

/-- Iterated `1+1D` Painleve-Gullstrand lattice wavepacket `psi_t` for arbitrary inhomogeneous `v`. -/
noncomputable def psiPGOrbit {N : ℕ} (dt : ℝ) (v : Fin N → ℝ)
    (ψ₀ : Fin N × Fin 2 → ℂ) : ℕ → Fin N × Fin 2 → ℂ
  | 0 => ψ₀
  | t + 1 => psiPGStep dt v (psiPGOrbit dt v ψ₀ t)

/-- Local two-component spinor norm density `|psi(x, 0)|^2 + |psi(x, 1)|^2` at spatial site `x`. -/
noncomputable def siteDensityPG {N : ℕ} (ψ : Fin N × Fin 2 → ℂ) (x : Fin N) : ℝ :=
  ‖ψ (x, 0)‖ ^ 2 + ‖ψ (x, 1)‖ ^ 2

/-- Uniform-`v` `2 x 2` Bloch Hamiltonian `hOnSitePG + e^{i k} hHopPG v + e^{-i k} hHopAdjPG v` of `H_PG`. -/
noncomputable def H_PG_bloch (v k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hOnSitePG + Complex.exp (Complex.I * (k : ℂ)) • hHopPG v +
    Complex.exp (-Complex.I * (k : ℂ)) • hHopAdjPG v

/-- Upper Painleve-Gullstrand lattice Bloch dispersion branch `E_+(v, k) = v sin k + 2 |sin(k/2)|`. -/
noncomputable def eigPGPlus (v k : ℝ) : ℝ :=
  v * Real.sin k + 2 * |Real.sin (k / 2)|

/-- Lower Painleve-Gullstrand lattice Bloch dispersion branch `E_-(v, k) = v sin k - 2 |sin(k/2)|`. -/
noncomputable def eigPGMinus (v k : ℝ) : ℝ :=
  v * Real.sin k - 2 * |Real.sin (k / 2)|

private lemma cNormSq_eq_sum_siteDensityPG {N : ℕ} (ψ : Fin N × Fin 2 → ℂ) :
    cNormSq ψ = ∑ x : Fin N, siteDensityPG ψ x := by
  unfold cNormSq siteDensityPG
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two]

private lemma psiPGOrbit_laws {N : ℕ} (dt : ℝ) (v : Fin N → ℝ) (ψ₀ : Fin N × Fin 2 → ℂ) :
    (∀ t : ℕ, cNormSq (psiPGOrbit dt v ψ₀ t) = cNormSq ψ₀) ∧
    (cNormSq ψ₀ ≤ 1 → ∀ (t : ℕ) (x : Fin N),
      siteDensityPG (psiPGOrbit dt v ψ₀ t) x ≤ 1 ∧
      ‖psiPGOrbit dt v ψ₀ t (x, 0)‖ ^ 2 ≤ 1 ∧
      ‖psiPGOrbit dt v ψ₀ t (x, 1)‖ ^ 2 ≤ 1) := by
  have hunit := UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 N dt v
  have hstep : ∀ t : ℕ, cNormSq (psiPGOrbit dt v ψ₀ t) = cNormSq ψ₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only [psiPGOrbit, psiPGStep]
      rw [hunit.2.2.2.1, ih]
  refine ⟨hstep, fun hnorm t x => ?_⟩
  have hle : siteDensityPG (psiPGOrbit dt v ψ₀ t) x ≤ ∑ y : Fin N, siteDensityPG (psiPGOrbit dt v ψ₀ t) y :=
    Finset.single_le_sum (fun y _ => by unfold siteDensityPG; positivity) (Finset.mem_univ x)
  rw [← cNormSq_eq_sum_siteDensityPG, hstep t] at hle
  have hsd : siteDensityPG (psiPGOrbit dt v ψ₀ t) x ≤ 1 := le_trans hle hnorm
  have h0 : ‖psiPGOrbit dt v ψ₀ t (x, 0)‖ ^ 2 ≤ 1 := by
    have hp : 0 ≤ ‖psiPGOrbit dt v ψ₀ t (x, 1)‖ ^ 2 := sq_nonneg _
    unfold siteDensityPG at hsd
    linarith
  have h1 : ‖psiPGOrbit dt v ψ₀ t (x, 1)‖ ^ 2 ≤ 1 := by
    have hp : 0 ≤ ‖psiPGOrbit dt v ψ₀ t (x, 0)‖ ^ 2 := sq_nonneg _
    unfold siteDensityPG at hsd
    linarith
  exact ⟨hsd, h0, h1⟩

private lemma pWH_mulVec_entry {N : ℕ} (ψ : Fin N × Fin 2 → ℂ) (x : Fin N) (a : Fin 2) :
    (P_WH N *ᵥ ψ) (x, a) = ψ (Fin.rev x, 1 - a) := by
  let q' : Fin N × Fin 2 := (Fin.rev x, 1 - a)
  have ha' : a ≠ 1 - a := by rcases fin2_cases a with rfl | rfl <;> decide
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q']
  · have hP : P_WH N (x, a) q' = 1 := by
      simp only [P_WH, Matrix.of_apply, q', Fin.rev_rev, ha', ne_eq, not_false_eq_true, and_self,
        ↓reduceIte]
    rw [hP, one_mul]
  · intro b _ hb
    have h0 : ¬(x = Fin.rev b.1 ∧ a ≠ b.2) := by
      rintro ⟨hx, ha⟩
      apply hb
      apply Prod.ext
      · apply Fin.ext
        have : b.1 = Fin.rev x := by
          calc b.1 = Fin.rev (Fin.rev b.1) := (Fin.rev_rev b.1).symm
            _ = Fin.rev x := by rw [← hx]
        simp [q', this]
      · apply Fin.ext
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b.2 with h2 | h2 <;>
          simp [q', h2] at ha ⊢
    simp only [P_WH, Matrix.of_apply, h0, ↓reduceIte, zero_mul]
  · intro hq'; exact absurd (Finset.mem_univ q') hq'

private lemma siteDensityPG_pWH {N : ℕ} (ψ : Fin N × Fin 2 → ℂ) (x : Fin N) :
    siteDensityPG (P_WH N *ᵥ ψ) x = siteDensityPG ψ (Fin.rev x) := by
  unfold siteDensityPG
  rw [pWH_mulVec_entry ψ x 0, pWH_mulVec_entry ψ x 1]
  simp [add_comm]

private lemma psiPGOrbit_pWH_commute {N : ℕ} (dt : ℝ) (v : Fin N → ℝ)
    (hodd : ∀ x : Fin N, v (Fin.rev x) = -v x) (ψ₀ : Fin N × Fin 2 → ℂ) (t : ℕ) :
    P_WH N *ᵥ psiPGOrbit dt v ψ₀ t = psiPGOrbit dt v (P_WH N *ᵥ ψ₀) t := by
  have hcomm :=
    (BlochZeroSum_WormholeParity_And_AutonomousEvapODE.2.1.1 N dt v).2.2.2 hodd |>.2
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [psiPGOrbit, psiPGStep]
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, ih]

private lemma exp_I_mul_add_neg' (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := by
  have hx1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have hx2 : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hx1, hx2]
  apply Complex.ext
  · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      show (2 : ℂ) * (Real.cos x : ℂ) = ((2 * Real.cos x : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    ring
  · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      show (2 : ℂ) * (Real.cos x : ℂ) = ((2 * Real.cos x : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_im]
    ring

private lemma exp_I_mul_sub_neg' (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  have hx1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have hx2 : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hx1, hx2]
  apply Complex.ext
  · rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      show 2 * Complex.I * (Real.sin x : ℂ) = ((2 * Real.sin x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      show 2 * Complex.I * (Real.sin x : ℂ) = ((2 * Real.sin x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma H_PG_bloch_formula (v k : ℝ) :
    H_PG_bloch v k =
      ((v * Real.sin k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        !![((Real.sin k : ℝ) : ℂ), ((1 - Real.cos k : ℝ) : ℂ);
           ((1 - Real.cos k : ℝ) : ℂ), -((Real.sin k : ℝ) : ℂ)] := by
  have hadd : Complex.exp (Complex.I * (k : ℂ)) + Complex.exp (-(Complex.I * (k : ℂ))) =
      2 * (Real.cos k : ℂ) := by
    simpa [neg_mul] using exp_I_mul_add_neg' k
  have hsub : Complex.exp (Complex.I * (k : ℂ)) - Complex.exp (-(Complex.I * (k : ℂ))) =
      2 * Complex.I * (Real.sin k : ℂ) := by
    simpa [neg_mul] using exp_I_mul_sub_neg' k
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [H_PG_bloch, hOnSitePG, hHopPG, hHopAdjPG, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero, zero_add, neg_mul]
  · calc _ = (-Complex.I / 2 * (1 + (v : ℂ))) *
            (Complex.exp (Complex.I * (k : ℂ)) - Complex.exp (-(Complex.I * (k : ℂ)))) := by push_cast; ring
      _ = (-Complex.I / 2 * (1 + (v : ℂ))) * (2 * Complex.I * (Real.sin k : ℂ)) := by rw [hsub]
      _ = -(Complex.I ^ 2) * (1 + (v : ℂ)) * (Real.sin k : ℂ) := by ring
      _ = _ := by rw [hI2]; push_cast; ring
  · calc _ = 1 - (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * (k : ℂ)) + Complex.exp (-(Complex.I * (k : ℂ)))) := by ring
      _ = 1 - (Real.cos k : ℂ) := by rw [hadd]; ring
      _ = _ := by push_cast; ring
  · calc _ = 1 - (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * (k : ℂ)) + Complex.exp (-(Complex.I * (k : ℂ)))) := by ring
      _ = 1 - (Real.cos k : ℂ) := by rw [hadd]; ring
      _ = _ := by push_cast; ring
  · calc _ = (-Complex.I / 2 * ((v : ℂ) - 1)) *
            (Complex.exp (Complex.I * (k : ℂ)) - Complex.exp (-(Complex.I * (k : ℂ)))) := by push_cast; ring
      _ = (-Complex.I / 2 * ((v : ℂ) - 1)) * (2 * Complex.I * (Real.sin k : ℂ)) := by rw [hsub]
      _ = -(Complex.I ^ 2) * ((v : ℂ) - 1) * (Real.sin k : ℂ) := by ring
      _ = _ := by rw [hI2]; push_cast; ring

private lemma H_PG_bloch_interior_eigen (N : ℕ) (v k : ℝ) (u : Fin 2 → ℂ)
    (x : Fin N) (hx0 : 0 < x.val) (hxN : x.val + 1 < N) (a : Fin 2) :
    let psi : Fin N × Fin 2 → ℂ := fun p =>
      Complex.exp (Complex.I * ((p.1.val : ℝ) * k : ℂ)) * u p.2
    (H_PG (fun _ => v) *ᵥ psi) (x, a) =
      Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) * (H_PG_bloch v k *ᵥ u) a := by
  let xm : Fin N := ⟨x.val - 1, by omega⟩
  let xp : Fin N := ⟨x.val + 1, hxN⟩
  have hxm_adj : xm.val + 1 = x.val := by dsimp [xm]; omega
  have hxm_ne : x ≠ xm := by intro h; have := congrArg Fin.val h; dsimp [xm] at this; omega
  have hxp_ne : x ≠ xp := by intro h; have := congrArg Fin.val h; dsimp [xp] at this; omega
  have hxm_xp : xm ≠ xp := by intro h; have := congrArg Fin.val h; dsimp [xm, xp] at this; omega
  have hnot_xp_x : ¬(xp.val + 1 = x.val) := by dsimp [xp]; omega
  have hnot_x_xm : ¬(x.val + 1 = xm.val) := by dsimp [xm]; omega
  have hexp_p : Complex.exp (Complex.I * ((xp.val : ℝ) * k : ℂ)) =
      Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [xp]
    push_cast
    ring
  have hexp_m : Complex.exp (Complex.I * ((xm.val : ℝ) * k : ℂ)) =
      Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    have hcast : (xm.val : ℝ) = (x.val : ℝ) - 1 := by
      have hx1 : 1 ≤ x.val := hx0
      simp [xm, Nat.cast_sub hx1]
    rw [hcast]
    push_cast
    ring
  dsimp only
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ y : Fin N, y ≠ x → y ≠ xp → y ≠ xm →
      (∑ b : Fin 2, H_PG (fun _ => v) (x, a) (y, b) *
        (Complex.exp (Complex.I * ((y.val : ℝ) * k : ℂ)) * u b)) = 0 := by
    intro y hyx hyxp hyxm
    refine Finset.sum_eq_zero fun b _ => ?_
    have h1 : x ≠ y := hyx.symm
    have h2 : x.val + 1 ≠ y.val := by
      intro h; apply hyxp; ext; exact h.symm
    have h3 : y.val + 1 ≠ x.val := by
      intro h; apply hyxm; ext; dsimp [xm]; omega
    simp [H_PG, h1, h2, h3]
  have hsumN : (∑ y : Fin N, ∑ b : Fin 2, H_PG (fun _ => v) (x, a) (y, b) *
        (Complex.exp (Complex.I * ((y.val : ℝ) * k : ℂ)) * u b)) =
      (∑ b : Fin 2, H_PG (fun _ => v) (x, a) (x, b) *
        (Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) * u b)) +
      (∑ b : Fin 2, H_PG (fun _ => v) (x, a) (xp, b) *
        (Complex.exp (Complex.I * ((xp.val : ℝ) * k : ℂ)) * u b)) +
      (∑ b : Fin 2, H_PG (fun _ => v) (x, a) (xm, b) *
        (Complex.exp (Complex.I * ((xm.val : ℝ) * k : ℂ)) * u b)) := by
    let F : Fin N → ℂ := fun y => ∑ b : Fin 2, H_PG (fun _ => v) (x, a) (y, b) *
      (Complex.exp (Complex.I * ((y.val : ℝ) * k : ℂ)) * u b)
    have hx_mem : x ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ x
    rw [← Finset.add_sum_erase Finset.univ F hx_mem]
    have hxp_mem : xp ∈ (Finset.univ : Finset (Fin N)).erase x :=
      Finset.mem_erase.2 ⟨hxp_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase ((Finset.univ : Finset (Fin N)).erase x) F hxp_mem]
    have hxm_mem : xm ∈ ((Finset.univ : Finset (Fin N)).erase x).erase xp :=
      Finset.mem_erase.2 ⟨hxm_xp, Finset.mem_erase.2 ⟨hxm_ne.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ F hxm_mem]
    have hrest : (∑ y ∈ (((Finset.univ : Finset (Fin N)).erase x).erase xp).erase xm, F y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hy
      exact hrow y hy.2.2.1 hy.2.1 hy.1
    rw [hrest, add_zero]
    ring
  rw [hsumN]
  have hmid : ∀ b : Fin 2, (v + v) / 2 = v := fun _ => by ring
  have ht1 : (∑ b : Fin 2, H_PG (fun _ => v) (x, a) (x, b) *
        (Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) * u b)) =
      Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) * ∑ b : Fin 2, hOnSitePG a b * u b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [H_PG]
    ring
  have ht2 : (∑ b : Fin 2, H_PG (fun _ => v) (x, a) (xp, b) *
        (Complex.exp (Complex.I * ((xp.val : ℝ) * k : ℂ)) * u b)) =
      Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) *
        ∑ b : Fin 2, (Complex.exp (Complex.I * (k : ℂ)) * hHopPG v a b) * u b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [H_PG, Matrix.of_apply, eq_false hxp_ne, ↓reduceIte]
    have hxpeq : x.val + 1 = xp.val := rfl
    simp only [hxpeq, ↓reduceIte, hexp_p]
    rw [show (v + v) / 2 = v by ring]
    ring
  have ht3 : (∑ b : Fin 2, H_PG (fun _ => v) (x, a) (xm, b) *
        (Complex.exp (Complex.I * ((xm.val : ℝ) * k : ℂ)) * u b)) =
      Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) *
        ∑ b : Fin 2, (Complex.exp (-Complex.I * (k : ℂ)) * hHopAdjPG v a b) * u b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [H_PG, Matrix.of_apply, eq_false hxm_ne, eq_false hnot_x_xm, hxm_adj, ↓reduceIte,
      hexp_m]
    rw [show (v + v) / 2 = v by ring]
    ring
  rw [ht1, ht2, ht3]
  simp only [H_PG_bloch, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib]
  ring

private lemma eigPG_laws (v k : ℝ) :
    eigPGPlus v k = omegaPlus v (W_2 1) k ∧
    (H_PG_bloch v k - (eigPGPlus v k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ∧
    (H_PG_bloch v k - (eigPGMinus v k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ∧
    (0 < k → k < Real.pi →
      HasDerivAt (eigPGPlus v) (v * Real.cos k + Real.cos (k / 2)) k ∧
      HasDerivAt (eigPGMinus v) (v * Real.cos k - Real.cos (k / 2)) k ∧
      vgPlus v (W_2 1) (dW_2 1) k = v * Real.cos k + Real.cos (k / 2)) := by
  have hrad : Real.sin k ^ 2 + (1 - Real.cos k) ^ 2 = 4 * Real.sin (k / 2) ^ 2 := by
    have hk : k = 2 * (k / 2) := by ring
    have hcos : 1 - Real.cos k = 2 * Real.sin (k / 2) ^ 2 := by
      conv_lhs => rw [hk, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (k / 2)]
    have hsin : Real.sin k = 2 * Real.sin (k / 2) * Real.cos (k / 2) := by
      conv_lhs => rw [hk, Real.sin_two_mul]
    calc Real.sin k ^ 2 + (1 - Real.cos k) ^ 2
        = 4 * Real.sin (k / 2) ^ 2 * (Real.cos (k / 2) ^ 2 + Real.sin (k / 2) ^ 2) := by
          rw [hsin, hcos]; ring
      _ = 4 * Real.sin (k / 2) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsqrt_rad : Real.sqrt (Real.sin k ^ 2 + (1 - Real.cos k) ^ 2) =
      2 * |Real.sin (k / 2)| := by
    rw [hrad, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num),
      Real.sqrt_sq_eq_abs]
  have homega : eigPGPlus v k = omegaPlus v (W_2 1) k := by
    unfold eigPGPlus omegaPlus E_rest W_2
    rw [one_mul, hsqrt_rad]
  have hdet_eq : ∀ lam : ℝ,
      (H_PG_bloch v k - (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        (((lam - v * Real.sin k) ^ 2 - 4 * Real.sin (k / 2) ^ 2 : ℝ) : ℂ) := by
    intro lam
    have hdet_raw : (H_PG_bloch v k - (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        (((lam - v * Real.sin k) ^ 2 - (Real.sin k ^ 2 + (1 - Real.cos k) ^ 2) : ℝ) : ℂ) := by
      rw [H_PG_bloch_formula, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero, zero_add]
      push_cast
      ring
    calc (H_PG_bloch v k - (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det
        = (((lam - v * Real.sin k) ^ 2 - (Real.sin k ^ 2 + (1 - Real.cos k) ^ 2) : ℝ) : ℂ) :=
          hdet_raw
      _ = (((lam - v * Real.sin k) ^ 2 - 4 * Real.sin (k / 2) ^ 2 : ℝ) : ℂ) := by
          rw [hrad]
  have hdetP : (H_PG_bloch v k - (eigPGPlus v k : ℂ) • 1).det = 0 := by
    rw [hdet_eq, Complex.ofReal_eq_zero]
    unfold eigPGPlus
    calc ((v * Real.sin k + 2 * |Real.sin (k / 2)|) - v * Real.sin k) ^ 2 - 4 * Real.sin (k / 2) ^ 2
        = 4 * |Real.sin (k / 2)| ^ 2 - 4 * Real.sin (k / 2) ^ 2 := by ring
      _ = 0 := by rw [sq_abs]; ring
  have hdetM : (H_PG_bloch v k - (eigPGMinus v k : ℂ) • 1).det = 0 := by
    rw [hdet_eq, Complex.ofReal_eq_zero]
    unfold eigPGMinus
    calc ((v * Real.sin k - 2 * |Real.sin (k / 2)|) - v * Real.sin k) ^ 2 - 4 * Real.sin (k / 2) ^ 2
        = 4 * |Real.sin (k / 2)| ^ 2 - 4 * Real.sin (k / 2) ^ 2 := by ring
      _ = 0 := by rw [sq_abs]; ring
  refine ⟨homega, hdetP, hdetM, fun h0 hpi => ?_⟩
  have hsin_pos : 0 < Real.sin (k / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_half : HasDerivAt (fun x => Real.sin (x / 2)) ((1 / 2 : ℝ) * Real.cos (k / 2)) k := by
    have hk2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) k := by
      simpa using (hasDerivAt_id' k).div_const 2
    have hs := (Real.hasDerivAt_sin (k / 2)).comp k hk2
    refine hs.congr_deriv ?_
    ring
  have heq_on : eigPGPlus v =ᶠ[𝓝 k] (fun x => v * Real.sin x + 2 * Real.sin (x / 2)) := by
    have hopen : IsOpen (Set.Ioo (0 : ℝ) Real.pi) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨h0, hpi⟩] with x hx
    have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    simp [eigPGPlus, abs_of_pos hsx]
  have heq_onM : eigPGMinus v =ᶠ[𝓝 k] (fun x => v * Real.sin x - 2 * Real.sin (x / 2)) := by
    have hopen : IsOpen (Set.Ioo (0 : ℝ) Real.pi) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨h0, hpi⟩] with x hx
    have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    simp [eigPGMinus, abs_of_pos hsx]
  have hdP_base : HasDerivAt (fun x => v * Real.sin x + 2 * Real.sin (x / 2))
      (v * Real.cos k + Real.cos (k / 2)) k := by
    refine (((Real.hasDerivAt_sin k).const_mul v).add (hsin_half.const_mul 2)).congr_deriv ?_
    ring
  have hdM_base : HasDerivAt (fun x => v * Real.sin x - 2 * Real.sin (x / 2))
      (v * Real.cos k - Real.cos (k / 2)) k := by
    refine (((Real.hasDerivAt_sin k).const_mul v).sub (hsin_half.const_mul 2)).congr_deriv ?_
    ring
  have hvg : vgPlus v (W_2 1) (dW_2 1) k = v * Real.cos k + Real.cos (k / 2) := by
    unfold vgPlus E_rest W_2 dW_2
    simp only [one_mul, hsqrt_rad, abs_of_pos hsin_pos]
    have hsin_dbl : Real.sin k = 2 * Real.sin (k / 2) * Real.cos (k / 2) := by
      conv_lhs => rw [show k = 2 * (k / 2) by ring, Real.sin_two_mul]
    have hnum : Real.sin k * Real.cos k + (1 - Real.cos k) * Real.sin k = Real.sin k := by ring
    rw [hnum, hsin_dbl]
    field_simp [hsin_pos.ne']
  exact ⟨hdP_base.congr_of_eventuallyEq heq_on, hdM_base.congr_of_eventuallyEq heq_onM, hvg⟩

/-! ## §3. Genuine `864`-Site `FCC12` Nonlinear Lichnerowicz PDE (`p = -7` & CMC `psi^5`) & `omegaFCC <= 2` (`CRY-180`, BX §3.8.3) -/

/-- Maximum combined local source `sup_x (rho_loc x + sigma x)` over the `864`-site `FCC12` lattice. -/
noncomputable def lichSrcMax (rho_loc sigma : FCC12 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : FCC12 => rho_loc x + sigma x)

/-- Maximum `sigma x` over the `864`-site `FCC12` lattice. -/
noncomputable def lichSigMax (sigma : FCC12 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty sigma

/-- Monotonizing damping shift `lambda = 7 * lichSigMax sigma` for the `p = -7` Picard iteration. -/
noncomputable def lichLambda (sigma : FCC12 → ℝ) : ℝ := 7 * lichSigMax sigma

/-- Global upper bound `1 + lichSrcMax / m^2` for the `864`-site `m^2`-screened Lichnerowicz PDE. -/
noncomputable def lichBound (m : ℝ) (rho_loc sigma : FCC12 → ℝ) : ℝ :=
  1 + lichSrcMax rho_loc sigma / m ^ 2

/-- Monotone `864`-site Picard step for `(-lapFCC psi) x + m^2 psi x = m^2 + rho_loc x + sigma x * psi x ^ (-7)`. -/
noncomputable def lichStep (m : ℝ) (rho_loc sigma psi : FCC12 → ℝ) (x : FCC12) : ℝ :=
  let lam := lichLambda sigma
  (m ^ 2 + rho_loc x + lam * psi x + sigma x * psi x ^ (-7 : ℤ) +
    ∑ e : Fin 12, psi (x + fccShiftVec e)) / (12 + m ^ 2 + lam)

/-- Monotone Picard iterate sequence `psi_n` starting from constant `1` on `FCC12`. -/
noncomputable def lichIter (m : ℝ) (rho_loc sigma : FCC12 → ℝ) : ℕ → FCC12 → ℝ
  | 0 => fun _ => 1
  | n + 1 => lichStep m rho_loc sigma (lichIter m rho_loc sigma n)

/-- Global upper bound `1 + lichSrcMax / c_K` for the `864`-site CMC `c_K psi^5` Lichnerowicz PDE. -/
noncomputable def lichCMCBound (c_K : ℝ) (rho_loc sigma : FCC12 → ℝ) : ℝ :=
  1 + lichSrcMax rho_loc sigma / c_K

/-- Monotonizing damping shift `Lambda = 5 * c_K * B^4 + 7 * lichSigMax sigma` for the `864`-site CMC `psi^5` PDE. -/
noncomputable def lichCMCLambda (c_K : ℝ) (rho_loc sigma : FCC12 → ℝ) : ℝ :=
  5 * c_K * (lichCMCBound c_K rho_loc sigma) ^ 4 + 7 * lichSigMax sigma

/-- Monotone `864`-site Picard step for `(-lapFCC psi) x + c_K psi x ^ 5 = c_K + rho_loc x + sigma x * psi x ^ (-7)`. -/
noncomputable def lichCMCStep (c_K : ℝ) (rho_loc sigma psi : FCC12 → ℝ) (x : FCC12) : ℝ :=
  let lam := lichCMCLambda c_K rho_loc sigma
  (c_K + rho_loc x + lam * psi x - c_K * psi x ^ 5 + sigma x * psi x ^ (-7 : ℤ) +
    ∑ e : Fin 12, psi (x + fccShiftVec e)) / (12 + lam)

/-- Monotone Picard iterate sequence `psi_n` for the `864`-site CMC `c_K psi^5` PDE. -/
noncomputable def lichCMCIter (c_K : ℝ) (rho_loc sigma : FCC12 → ℝ) : ℕ → FCC12 → ℝ
  | 0 => fun _ => 1
  | n + 1 => lichCMCStep c_K rho_loc sigma (lichCMCIter c_K rho_loc sigma n)

private lemma negLapFCC_eq_twelve_sub (ψ : FCC12 → ℝ) (x : FCC12) :
    (-lapFCC ψ) x = 12 * ψ x - ∑ e : Fin 12, ψ (x + fccShiftVec e) := by
  unfold lapFCC DiscreteMaxwellFCC.divFCC DiscreteMaxwellFCC.d0FCC
  simp only [Pi.neg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma negLapFCC_at_max (d : FCC12 → ℝ) (xmax : FCC12)
    (hmax : ∀ y : FCC12, d y ≤ d xmax) :
    0 ≤ (-lapFCC d) xmax := by
  have h1 : ∀ e : Fin 12, 0 ≤ d xmax - d (xmax + fccShiftVec e) := fun e =>
    sub_nonneg.2 (hmax (xmax + fccShiftVec e))
  have hsum : 0 ≤ ∑ e : Fin 12, (d xmax - d (xmax + fccShiftVec e)) :=
    Finset.sum_nonneg fun e _ => h1 e
  have heq : (-lapFCC d) xmax = ∑ e : Fin 12, (d xmax - d (xmax + fccShiftVec e)) := by
    rw [negLapFCC_eq_twelve_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [heq]
  exact hsum

private lemma negLapFCC_at_min (d : FCC12 → ℝ) (xmin : FCC12)
    (hmin : ∀ y : FCC12, d xmin ≤ d y) :
    (-lapFCC d) xmin ≤ 0 := by
  have h1 : ∀ e : Fin 12, d xmin - d (xmin + fccShiftVec e) ≤ 0 := fun e =>
    sub_nonpos.2 (hmin (xmin + fccShiftVec e))
  have hsum : ∑ e : Fin 12, (d xmin - d (xmin + fccShiftVec e)) ≤ 0 :=
    Finset.sum_nonpos fun e _ => h1 e
  have heq : (-lapFCC d) xmin = ∑ e : Fin 12, (d xmin - d (xmin + fccShiftVec e)) := by
    rw [negLapFCC_eq_twelve_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [heq]
  exact hsum

private lemma zpow_neg_seven (a : ℝ) : a ^ (-7 : ℤ) = (a ^ 7)⁻¹ := by
  rw [show (-7 : ℤ) = -((7 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]

private lemma zpow_neg7_mono_diff {u v s : ℝ} (hs : 0 ≤ s) (hu : 1 ≤ u) (huv : u ≤ v) :
    s * u ^ (-7 : ℤ) - s * v ^ (-7 : ℤ) ≤ 7 * s * (v - u) := by
  have hv1 : 1 ≤ v := le_trans hu huv
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hz1 : u ^ (-7 : ℤ) = (u ^ 7)⁻¹ := zpow_neg_seven u
  have hz2 : v ^ (-7 : ℤ) = (v ^ 7)⁻¹ := zpow_neg_seven v
  rw [hz1, hz2]
  have hdiff : u ^ 7 * v ^ 7 * ((u ^ 7)⁻¹ - (v ^ 7)⁻¹) = v ^ 7 - u ^ 7 := by
    field_simp [pow_ne_zero 7 hu0.ne', pow_ne_zero 7 hv0.ne']
  have hfac : v ^ 7 - u ^ 7 = (v - u) *
      (v ^ 6 + v ^ 5 * u + v ^ 4 * u ^ 2 + v ^ 3 * u ^ 3 + v ^ 2 * u ^ 4 + v * u ^ 5 + u ^ 6) := by
    ring
  have hbound : v ^ 6 + v ^ 5 * u + v ^ 4 * u ^ 2 + v ^ 3 * u ^ 3 + v ^ 2 * u ^ 4 + v * u ^ 5 + u ^ 6 ≤
      7 * (u ^ 7 * v ^ 7) := by
    have h1 : v ^ 6 ≤ u ^ 7 * v ^ 7 := by
      have hu7 : 1 ≤ u ^ 7 := one_le_pow₀ hu
      have hv6 : 0 ≤ v ^ 6 := pow_nonneg hv0.le 6
      nlinarith [mul_le_mul_of_nonneg_right hu7 hv6, show v ^ 6 ≤ v ^ 7 by
        calc v ^ 6 = v ^ 6 * 1 := (mul_one _).symm
          _ ≤ v ^ 6 * v := mul_le_mul_of_nonneg_left hv1 hv6
          _ = v ^ 7 := by ring]
    have h2 : v ^ 5 * u ≤ u ^ 7 * v ^ 7 := by
      have hvp : v ^ 5 ≤ v ^ 7 := by
        have hv5 : 0 ≤ v ^ 5 := pow_nonneg hv0.le 5
        have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
        nlinarith [mul_le_mul_of_nonneg_left hv2 hv5]
      have hup : u ≤ u ^ 7 := by
        have hu6 : 1 ≤ u ^ 6 := one_le_pow₀ hu
        nlinarith [mul_le_mul_of_nonneg_left hu6 hu0.le]
      exact mul_le_mul hvp hup hu0.le (pow_nonneg hv0.le 7) |>.trans_eq (by ring)
    have h3 : v ^ 4 * u ^ 2 ≤ u ^ 7 * v ^ 7 := by
      have hvp : v ^ 4 ≤ v ^ 7 := by
        have hv4 : 0 ≤ v ^ 4 := pow_nonneg hv0.le 4
        have hv3 : 1 ≤ v ^ 3 := one_le_pow₀ hv1
        nlinarith [mul_le_mul_of_nonneg_left hv3 hv4]
      have hup : u ^ 2 ≤ u ^ 7 := by
        have hu5 : 1 ≤ u ^ 5 := one_le_pow₀ hu
        nlinarith [mul_le_mul_of_nonneg_left hu5 (pow_nonneg hu0.le 2)]
      exact mul_le_mul hvp hup (pow_nonneg hu0.le 2) (pow_nonneg hv0.le 7) |>.trans_eq (by ring)
    have h4 : v ^ 3 * u ^ 3 ≤ u ^ 7 * v ^ 7 := by
      have hvp : v ^ 3 ≤ v ^ 7 := by
        have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv0.le 3
        have hv4 : 1 ≤ v ^ 4 := one_le_pow₀ hv1
        nlinarith [mul_le_mul_of_nonneg_left hv4 hv3]
      have hup : u ^ 3 ≤ u ^ 7 := by
        have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
        nlinarith [mul_le_mul_of_nonneg_left hu4 (pow_nonneg hu0.le 3)]
      exact mul_le_mul hvp hup (pow_nonneg hu0.le 3) (pow_nonneg hv0.le 7) |>.trans_eq (by ring)
    have h5 : v ^ 2 * u ^ 4 ≤ u ^ 7 * v ^ 7 := by
      have hvp : v ^ 2 ≤ v ^ 7 := by
        have hv2 : 0 ≤ v ^ 2 := pow_nonneg hv0.le 2
        have hv5 : 1 ≤ v ^ 5 := one_le_pow₀ hv1
        nlinarith [mul_le_mul_of_nonneg_left hv5 hv2]
      have hup : u ^ 4 ≤ u ^ 7 := by
        have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
        nlinarith [mul_le_mul_of_nonneg_left hu3 (pow_nonneg hu0.le 4)]
      exact mul_le_mul hvp hup (pow_nonneg hu0.le 4) (pow_nonneg hv0.le 7) |>.trans_eq (by ring)
    have h6 : v * u ^ 5 ≤ u ^ 7 * v ^ 7 := by
      have hvp : v ≤ v ^ 7 := by
        have hv6 : 1 ≤ v ^ 6 := one_le_pow₀ hv1
        nlinarith [mul_le_mul_of_nonneg_left hv6 hv0.le]
      have hup : u ^ 5 ≤ u ^ 7 := by
        have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
        nlinarith [mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu0.le 5)]
      exact mul_le_mul hvp hup (pow_nonneg hu0.le 5) (pow_nonneg hv0.le 7) |>.trans_eq (by ring)
    have h7 : u ^ 6 ≤ u ^ 7 * v ^ 7 := by
      have hv7 : 1 ≤ v ^ 7 := one_le_pow₀ hv1
      have hu6 : 0 ≤ u ^ 6 := pow_nonneg hu0.le 6
      have hup : u ^ 6 ≤ u ^ 7 := by
        nlinarith [mul_le_mul_of_nonneg_left hu hu6]
      nlinarith [mul_le_mul_of_nonneg_right hv7 (pow_nonneg hu0.le 7)]
    linarith
  have hden_pos : 0 < u ^ 7 * v ^ 7 := by positivity
  have hsub_nn : 0 ≤ v - u := sub_nonneg.2 huv
  have hinv_le : (u ^ 7)⁻¹ - (v ^ 7)⁻¹ ≤ 7 * (v - u) := by
    have hmul : (u ^ 7)⁻¹ - (v ^ 7)⁻¹ = (v ^ 7 - u ^ 7) / (u ^ 7 * v ^ 7) := by
      field_simp [pow_ne_zero 7 hu0.ne', pow_ne_zero 7 hv0.ne']
    rw [hmul, div_le_iff₀ hden_pos, hfac]
    calc (v - u) * (v ^ 6 + v ^ 5 * u + v ^ 4 * u ^ 2 + v ^ 3 * u ^ 3 +
            v ^ 2 * u ^ 4 + v * u ^ 5 + u ^ 6)
        ≤ (v - u) * (7 * (u ^ 7 * v ^ 7)) := mul_le_mul_of_nonneg_left hbound hsub_nn
      _ = 7 * (v - u) * (u ^ 7 * v ^ 7) := by ring
  have hs' := mul_le_mul_of_nonneg_left hinv_le hs
  linarith

private lemma lich_src_bounds (rho_loc sigma : FCC12 → ℝ)
    (hrho : ∀ x, 0 ≤ rho_loc x) (hsig : ∀ x, 0 ≤ sigma x) :
    (∀ x, rho_loc x + sigma x ≤ lichSrcMax rho_loc sigma) ∧
    0 ≤ lichSrcMax rho_loc sigma ∧
    (∀ x, sigma x ≤ lichSigMax sigma) ∧
    0 ≤ lichSigMax sigma ∧
    0 ≤ lichLambda sigma := by
  have h1 : ∀ x, rho_loc x + sigma x ≤ lichSrcMax rho_loc sigma := fun x =>
    Finset.le_sup' (fun y : FCC12 => rho_loc y + sigma y) (Finset.mem_univ x)
  have h2 : 0 ≤ lichSrcMax rho_loc sigma :=
    le_trans (add_nonneg (hrho 0) (hsig 0)) (h1 0)
  have h3 : ∀ x, sigma x ≤ lichSigMax sigma := fun x =>
    Finset.le_sup' sigma (Finset.mem_univ x)
  have h4 : 0 ≤ lichSigMax sigma := le_trans (hsig 0) (h3 0)
  have h5 : 0 ≤ lichLambda sigma := by unfold lichLambda; linarith
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma lich_screened_unique {m : ℝ} {rho_loc sigma : FCC12 → ℝ}
    (hm : m ≠ 0) (hsig : ∀ x, 0 ≤ sigma x)
    {ψ₁ ψ₂ : FCC12 → ℝ}
    (h1pos : ∀ x, 0 < ψ₁ x) (h2pos : ∀ x, 0 < ψ₂ x)
    (heq1 : ∀ x, (-lapFCC ψ₁) x + m ^ 2 * ψ₁ x = m ^ 2 + rho_loc x + sigma x * ψ₁ x ^ (-7 : ℤ))
    (heq2 : ∀ x, (-lapFCC ψ₂) x + m ^ 2 * ψ₂ x = m ^ 2 + rho_loc x + sigma x * ψ₂ x ^ (-7 : ℤ)) :
    ψ₁ = ψ₂ := by
  have hle : ∀ ψₐ ψ_b : FCC12 → ℝ,
      (∀ x, 0 < ψₐ x) → (∀ x, 0 < ψ_b x) →
      (∀ x, (-lapFCC ψₐ) x + m ^ 2 * ψₐ x = m ^ 2 + rho_loc x + sigma x * ψₐ x ^ (-7 : ℤ)) →
      (∀ x, (-lapFCC ψ_b) x + m ^ 2 * ψ_b x = m ^ 2 + rho_loc x + sigma x * ψ_b x ^ (-7 : ℤ)) →
      ∀ x, ψₐ x ≤ ψ_b x := by
    intro ψₐ ψ_b ha hb hea heb
    let d : FCC12 → ℝ := fun x => ψₐ x - ψ_b x
    obtain ⟨xmax, _, hxmax⟩ := Finset.univ.exists_max_image d Finset.univ_nonempty
    have hlap_nn : 0 ≤ (-lapFCC d) xmax := negLapFCC_at_max d xmax (fun y => hxmax y (Finset.mem_univ y))
    have hlap_eq : (-lapFCC d) xmax = (-lapFCC ψₐ) xmax - (-lapFCC ψ_b) xmax := by
      rw [negLapFCC_eq_twelve_sub, negLapFCC_eq_twelve_sub, negLapFCC_eq_twelve_sub]
      simp only [d, Finset.sum_sub_distrib]
      ring
    have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    by_contra hnot
    push Not at hnot
    obtain ⟨x0, hx0⟩ := hnot
    have hdx_pos : 0 < d xmax := lt_of_lt_of_le (sub_pos.2 hx0) (hxmax x0 (Finset.mem_univ x0))
    have hlt : ψ_b xmax < ψₐ xmax := sub_pos.1 hdx_pos
    have hpow_lt : ψ_b xmax ^ 7 < ψₐ xmax ^ 7 := by gcongr; exact (hb xmax).le
    have hinv_lt : (ψₐ xmax ^ 7)⁻¹ < (ψ_b xmax ^ 7)⁻¹ :=
      inv_strictAnti₀ (pow_pos (hb xmax) 7) hpow_lt
    have hz_a : ψₐ xmax ^ (-7 : ℤ) = (ψₐ xmax ^ 7)⁻¹ := zpow_neg_seven (ψₐ xmax)
    have hz_b : ψ_b xmax ^ (-7 : ℤ) = (ψ_b xmax ^ 7)⁻¹ := zpow_neg_seven (ψ_b xmax)
    have hrhs_le : sigma xmax * (ψₐ xmax ^ (-7 : ℤ) - ψ_b xmax ^ (-7 : ℤ)) ≤ 0 := by
      rw [hz_a, hz_b]
      exact mul_nonpos_of_nonneg_of_nonpos (hsig xmax) (sub_nonpos.2 hinv_lt.le)
    have hlhs_pos : 0 < (-lapFCC d) xmax + m ^ 2 * d xmax := by
      linarith [mul_pos hm2 hdx_pos]
    have hdiff_eq : (-lapFCC d) xmax + m ^ 2 * d xmax =
        sigma xmax * (ψₐ xmax ^ (-7 : ℤ) - ψ_b xmax ^ (-7 : ℤ)) := by
      rw [hlap_eq]
      have h1 := hea xmax
      have h2 := heb xmax
      dsimp only [d]
      linarith
    linarith
  ext x
  exact le_antisymm (hle ψ₁ ψ₂ h1pos h2pos heq1 heq2 x) (hle ψ₂ ψ₁ h2pos h1pos heq2 heq1 x)

private lemma lich_screened_exists_and_bounds {m : ℝ} {rho_loc sigma : FCC12 → ℝ}
    (hm : m ≠ 0) (hrho : ∀ x, 0 ≤ rho_loc x) (hsig : ∀ x, 0 ≤ sigma x) :
    ∃ ψ : FCC12 → ℝ,
      (∀ x, 1 ≤ ψ x ∧ ψ x ≤ lichBound m rho_loc sigma) ∧
      (∀ x, (-lapFCC ψ) x + m ^ 2 * ψ x = m ^ 2 + rho_loc x + sigma x * ψ x ^ (-7 : ℤ)) := by
  obtain ⟨hsrc_le, hsrc_nn, hsig_le, hsig_nn, hlam_nn⟩ := lich_src_bounds rho_loc sigma hrho hsig
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hB1 : 1 ≤ lichBound m rho_loc sigma := by
    unfold lichBound
    linarith [div_nonneg hsrc_nn hm2_pos.le]
  have hden_pos : 0 < 12 + m ^ 2 + lichLambda sigma := by linarith
  have hstep_mono : ∀ ψ₁ ψ₂ : FCC12 → ℝ,
      (∀ x, 1 ≤ ψ₁ x) → (∀ x, ψ₁ x ≤ ψ₂ x) →
      ∀ x, lichStep m rho_loc sigma ψ₁ x ≤ lichStep m rho_loc sigma ψ₂ x := by
    intro ψ₁ ψ₂ h1 h12 x
    unfold lichStep
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hsum_le : ∑ e : Fin 12, ψ₁ (x + fccShiftVec e) ≤
        ∑ e : Fin 12, ψ₂ (x + fccShiftVec e) :=
      Finset.sum_le_sum fun e _ => h12 (x + fccShiftVec e)
    have hz_diff := zpow_neg7_mono_diff (hsig x) (h1 x) (h12 x)
    have hlam_diff : sigma x * ψ₁ x ^ (-7 : ℤ) - sigma x * ψ₂ x ^ (-7 : ℤ) ≤
        lichLambda sigma * (ψ₂ x - ψ₁ x) := by
      have h7 : 7 * sigma x ≤ lichLambda sigma := by
        unfold lichLambda; linarith [hsig_le x]
      exact le_trans hz_diff (mul_le_mul_of_nonneg_right h7 (sub_nonneg.2 (h12 x)))
    linarith
  have hstep_ge1 : ∀ x, 1 ≤ lichStep m rho_loc sigma (fun _ => 1) x := by
    intro x
    unfold lichStep
    rw [le_div_iff₀ hden_pos]
    simp only [_root_.one_zpow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith [hrho x, hsig x]
  have hstep_leB : ∀ x, lichStep m rho_loc sigma (fun _ => lichBound m rho_loc sigma) x ≤
      lichBound m rho_loc sigma := by
    intro x
    let B := lichBound m rho_loc sigma
    unfold lichStep
    rw [div_le_iff₀ hden_pos]
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    have hBz : B ^ (-7 : ℤ) ≤ 1 := by
      have hz : B ^ (-7 : ℤ) = (B ^ 7)⁻¹ := zpow_neg_seven B
      rw [hz]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    have hm2B : m ^ 2 * B = m ^ 2 + lichSrcMax rho_loc sigma := by
      unfold B lichBound
      field_simp [hm2_pos.ne']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hsigB : sigma x * B ^ (-7 : ℤ) ≤ sigma x := by
      calc sigma x * B ^ (-7 : ℤ) ≤ sigma x * 1 := mul_le_mul_of_nonneg_left hBz (hsig x)
        _ = sigma x := mul_one _
    have hsrcB : rho_loc x + sigma x * B ^ (-7 : ℤ) ≤ lichSrcMax rho_loc sigma := by
      linarith [hsrc_le x, hsigB]
    linarith
  have hiter_props : ∀ n : ℕ,
      (∀ x, 1 ≤ lichIter m rho_loc sigma n x) ∧
      (∀ x, lichIter m rho_loc sigma n x ≤ lichIter m rho_loc sigma (n + 1) x) ∧
      (∀ x, lichIter m rho_loc sigma n x ≤ lichBound m rho_loc sigma) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => le_rfl, fun x => hstep_ge1 x, fun _ => hB1⟩
    | succ n ih =>
      refine ⟨fun x => le_trans (ih.1 x) (ih.2.1 x),
        fun x => hstep_mono _ _ ih.1 ih.2.1 x,
        fun x => le_trans (hstep_mono _ _ ih.1 ih.2.2 x) (hstep_leB x)⟩
  have hmono_pt : ∀ x : FCC12, Monotone (fun n => lichIter m rho_loc sigma n x) :=
    fun x => monotone_nat_of_le_succ fun n => (hiter_props n).2.1 x
  have hbdd_pt : ∀ x : FCC12, BddAbove (Set.range (fun n => lichIter m rho_loc sigma n x)) :=
    fun x => ⟨lichBound m rho_loc sigma, Set.forall_mem_range.2 fun n => (hiter_props n).2.2 x⟩
  let ψ : FCC12 → ℝ := fun x => ⨆ n : ℕ, lichIter m rho_loc sigma n x
  have hψ_bounds : ∀ x, 1 ≤ ψ x ∧ ψ x ≤ lichBound m rho_loc sigma := fun x =>
    ⟨le_trans (le_rfl) (le_ciSup (hbdd_pt x) 0), ciSup_le fun n => (hiter_props n).2.2 x⟩
  have htend : ∀ x : FCC12, Tendsto (fun n => lichIter m rho_loc sigma n x) atTop (𝓝 (ψ x)) :=
    fun x => tendsto_atTop_ciSup (hmono_pt x) (hbdd_pt x)
  have hψ_step : ∀ x : FCC12, ψ x = lichStep m rho_loc sigma ψ x := by
    intro x
    have hL : Tendsto (fun n => lichIter m rho_loc sigma (n + 1) x) atTop (𝓝 (ψ x)) :=
      (tendsto_add_atTop_iff_nat 1).2 (htend x)
    have hψ_ne : ψ x ≠ 0 := by linarith [(hψ_bounds x).1]
    have hz_tend : Tendsto (fun n => lichIter m rho_loc sigma n x ^ (-7 : ℤ)) atTop
        (𝓝 (ψ x ^ (-7 : ℤ))) := by
      have heq_f : (fun n => lichIter m rho_loc sigma n x ^ (-7 : ℤ)) =
          fun n => (lichIter m rho_loc sigma n x ^ 7)⁻¹ := by
        ext n
        exact zpow_neg_seven (lichIter m rho_loc sigma n x)
      have heq_l : ψ x ^ (-7 : ℤ) = (ψ x ^ 7)⁻¹ := zpow_neg_seven (ψ x)
      rw [heq_f, heq_l]
      exact ((htend x).pow 7).inv₀ (pow_ne_zero 7 hψ_ne)
    have hsum_tend : Tendsto (fun n => ∑ e : Fin 12, lichIter m rho_loc sigma n (x + fccShiftVec e))
        atTop (𝓝 (∑ e : Fin 12, ψ (x + fccShiftVec e))) :=
      tendsto_finsetSum Finset.univ fun e _ => htend (x + fccShiftVec e)
    have hnum_tend : Tendsto (fun n => m ^ 2 + rho_loc x + lichLambda sigma * lichIter m rho_loc sigma n x +
        sigma x * lichIter m rho_loc sigma n x ^ (-7 : ℤ) +
        ∑ e : Fin 12, lichIter m rho_loc sigma n (x + fccShiftVec e)) atTop
        (𝓝 (m ^ 2 + rho_loc x + lichLambda sigma * ψ x + sigma x * ψ x ^ (-7 : ℤ) +
          ∑ e : Fin 12, ψ (x + fccShiftVec e))) :=
      (((((tendsto_const_nhds.add tendsto_const_nhds).add (tendsto_const_nhds.mul (htend x))).add
        (tendsto_const_nhds.mul hz_tend)).add hsum_tend))
    have hR : Tendsto (fun n => lichStep m rho_loc sigma (lichIter m rho_loc sigma n) x)
        atTop (𝓝 (lichStep m rho_loc sigma ψ x)) :=
      hnum_tend.div_const (12 + m ^ 2 + lichLambda sigma)
    have heq_seq : (fun n => lichIter m rho_loc sigma (n + 1) x) =
        fun n => lichStep m rho_loc sigma (lichIter m rho_loc sigma n) x := rfl
    rw [heq_seq] at hL
    exact tendsto_nhds_unique hL hR
  refine ⟨ψ, hψ_bounds, fun x => ?_⟩
  have hx := hψ_step x
  unfold lichStep at hx
  have hmul : ψ x * (12 + m ^ 2 + lichLambda sigma) =
      m ^ 2 + rho_loc x + lichLambda sigma * ψ x + sigma x * ψ x ^ (-7 : ℤ) +
        ∑ e : Fin 12, ψ (x + fccShiftVec e) := (eq_div_iff hden_pos.ne').1 hx
  rw [negLapFCC_eq_twelve_sub]
  linarith

private lemma lich_cmc_unique {c_K : ℝ} {rho_loc sigma : FCC12 → ℝ}
    (hcK : 0 < c_K) (hsig : ∀ x, 0 ≤ sigma x)
    {ψ₁ ψ₂ : FCC12 → ℝ}
    (h1pos : ∀ x, 0 < ψ₁ x) (h2pos : ∀ x, 0 < ψ₂ x)
    (heq1 : ∀ x, (-lapFCC ψ₁) x + c_K * ψ₁ x ^ 5 = c_K + rho_loc x + sigma x * ψ₁ x ^ (-7 : ℤ))
    (heq2 : ∀ x, (-lapFCC ψ₂) x + c_K * ψ₂ x ^ 5 = c_K + rho_loc x + sigma x * ψ₂ x ^ (-7 : ℤ)) :
    ψ₁ = ψ₂ := by
  have hle : ∀ ψₐ ψ_b : FCC12 → ℝ,
      (∀ x, 0 < ψₐ x) → (∀ x, 0 < ψ_b x) →
      (∀ x, (-lapFCC ψₐ) x + c_K * ψₐ x ^ 5 = c_K + rho_loc x + sigma x * ψₐ x ^ (-7 : ℤ)) →
      (∀ x, (-lapFCC ψ_b) x + c_K * ψ_b x ^ 5 = c_K + rho_loc x + sigma x * ψ_b x ^ (-7 : ℤ)) →
      ∀ x, ψₐ x ≤ ψ_b x := by
    intro ψₐ ψ_b ha hb hea heb
    let d : FCC12 → ℝ := fun x => ψₐ x - ψ_b x
    obtain ⟨xmax, _, hxmax⟩ := Finset.univ.exists_max_image d Finset.univ_nonempty
    have hlap_nn : 0 ≤ (-lapFCC d) xmax := negLapFCC_at_max d xmax (fun y => hxmax y (Finset.mem_univ y))
    have hlap_eq : (-lapFCC d) xmax = (-lapFCC ψₐ) xmax - (-lapFCC ψ_b) xmax := by
      rw [negLapFCC_eq_twelve_sub, negLapFCC_eq_twelve_sub, negLapFCC_eq_twelve_sub]
      simp only [d, Finset.sum_sub_distrib]
      ring
    by_contra hnot
    push Not at hnot
    obtain ⟨x0, hx0⟩ := hnot
    have hdx_pos : 0 < d xmax := lt_of_lt_of_le (sub_pos.2 hx0) (hxmax x0 (Finset.mem_univ x0))
    have hlt : ψ_b xmax < ψₐ xmax := sub_pos.1 hdx_pos
    have hpow5_lt : ψ_b xmax ^ 5 < ψₐ xmax ^ 5 := by gcongr; exact (hb xmax).le
    have hpow7_lt : ψ_b xmax ^ 7 < ψₐ xmax ^ 7 := by gcongr; exact (hb xmax).le
    have hinv_lt : (ψₐ xmax ^ 7)⁻¹ < (ψ_b xmax ^ 7)⁻¹ :=
      inv_strictAnti₀ (pow_pos (hb xmax) 7) hpow7_lt
    have hz_a : ψₐ xmax ^ (-7 : ℤ) = (ψₐ xmax ^ 7)⁻¹ := zpow_neg_seven (ψₐ xmax)
    have hz_b : ψ_b xmax ^ (-7 : ℤ) = (ψ_b xmax ^ 7)⁻¹ := zpow_neg_seven (ψ_b xmax)
    have hrhs_le : sigma xmax * (ψₐ xmax ^ (-7 : ℤ) - ψ_b xmax ^ (-7 : ℤ)) ≤ 0 := by
      rw [hz_a, hz_b]
      exact mul_nonpos_of_nonneg_of_nonpos (hsig xmax) (sub_nonpos.2 hinv_lt.le)
    have hc_pos : 0 < c_K * (ψₐ xmax ^ 5 - ψ_b xmax ^ 5) :=
      mul_pos hcK (sub_pos.2 hpow5_lt)
    have hlhs_pos : 0 < (-lapFCC d) xmax + c_K * (ψₐ xmax ^ 5 - ψ_b xmax ^ 5) := by linarith
    have hdiff_eq : (-lapFCC d) xmax + c_K * (ψₐ xmax ^ 5 - ψ_b xmax ^ 5) =
        sigma xmax * (ψₐ xmax ^ (-7 : ℤ) - ψ_b xmax ^ (-7 : ℤ)) := by
      rw [hlap_eq]
      have h1 := hea xmax
      have h2 := heb xmax
      linarith
    linarith
  ext x
  exact le_antisymm (hle ψ₁ ψ₂ h1pos h2pos heq1 heq2 x) (hle ψ₂ ψ₁ h2pos h1pos heq2 heq1 x)

private lemma lich_cmc_exists_and_bounds {c_K : ℝ} {rho_loc sigma : FCC12 → ℝ}
    (hcK : 0 < c_K) (hrho : ∀ x, 0 ≤ rho_loc x) (hsig : ∀ x, 0 ≤ sigma x) :
    ∃ ψ : FCC12 → ℝ,
      (∀ x, 1 ≤ ψ x ∧ ψ x ≤ lichCMCBound c_K rho_loc sigma) ∧
      (∀ x, (-lapFCC ψ) x + c_K * ψ x ^ 5 = c_K + rho_loc x + sigma x * ψ x ^ (-7 : ℤ)) := by
  obtain ⟨hsrc_le, hsrc_nn, hsig_le, hsig_nn, _⟩ := lich_src_bounds rho_loc sigma hrho hsig
  let B := lichCMCBound c_K rho_loc sigma
  let Lam := lichCMCLambda c_K rho_loc sigma
  have hB1 : 1 ≤ B := by
    dsimp [B, lichCMCBound]
    linarith [div_nonneg hsrc_nn hcK.le]
  have hB_pos : 0 < B := by linarith
  have hLam_nn : 0 ≤ Lam := by
    dsimp [Lam, lichCMCLambda]
    positivity
  have hden_pos : 0 < 12 + Lam := by linarith
  have hstep_mono : ∀ ψ₁ ψ₂ : FCC12 → ℝ,
      (∀ x, 1 ≤ ψ₁ x ∧ ψ₁ x ≤ B) → (∀ x, 1 ≤ ψ₂ x ∧ ψ₂ x ≤ B) →
      (∀ x, ψ₁ x ≤ ψ₂ x) →
      ∀ x, lichCMCStep c_K rho_loc sigma ψ₁ x ≤ lichCMCStep c_K rho_loc sigma ψ₂ x := by
    intro ψ₁ ψ₂ h1 h2 h12 x
    unfold lichCMCStep
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hsum_le : ∑ e : Fin 12, ψ₁ (x + fccShiftVec e) ≤
        ∑ e : Fin 12, ψ₂ (x + fccShiftVec e) :=
      Finset.sum_le_sum fun e _ => h12 (x + fccShiftVec e)
    have hz_diff := zpow_neg7_mono_diff (hsig x) (h1 x).1 (h12 x)
    have h7_le : 7 * sigma x ≤ 7 * lichSigMax sigma := by linarith [hsig_le x]
    have hpow5_diff : c_K * (ψ₂ x ^ 5 - ψ₁ x ^ 5) ≤ 5 * c_K * B ^ 4 * (ψ₂ x - ψ₁ x) := by
      have u1 : 0 ≤ ψ₁ x := by linarith [(h1 x).1]
      have v1 : 0 ≤ ψ₂ x := by linarith [(h2 x).1]
      have ule : ψ₁ x ≤ B := (h1 x).2
      have vle : ψ₂ x ≤ B := (h2 x).2
      have hfac : ψ₂ x ^ 5 - ψ₁ x ^ 5 = (ψ₂ x - ψ₁ x) *
          (ψ₂ x ^ 4 + ψ₂ x ^ 3 * ψ₁ x + ψ₂ x ^ 2 * ψ₁ x ^ 2 + ψ₂ x * ψ₁ x ^ 3 + ψ₁ x ^ 4) := by
        ring
      have hb4 : ψ₂ x ^ 4 + ψ₂ x ^ 3 * ψ₁ x + ψ₂ x ^ 2 * ψ₁ x ^ 2 + ψ₂ x * ψ₁ x ^ 3 + ψ₁ x ^ 4 ≤
          5 * B ^ 4 := by
        have p4v : ψ₂ x ^ 4 ≤ B ^ 4 := by gcongr
        have p31 : ψ₂ x ^ 3 * ψ₁ x ≤ B ^ 4 := by
          calc ψ₂ x ^ 3 * ψ₁ x ≤ B ^ 3 * B := by gcongr
            _ = B ^ 4 := by ring
        have p22 : ψ₂ x ^ 2 * ψ₁ x ^ 2 ≤ B ^ 4 := by
          calc ψ₂ x ^ 2 * ψ₁ x ^ 2 ≤ B ^ 2 * B ^ 2 := by gcongr
            _ = B ^ 4 := by ring
        have p13 : ψ₂ x * ψ₁ x ^ 3 ≤ B ^ 4 := by
          calc ψ₂ x * ψ₁ x ^ 3 ≤ B * B ^ 3 := by gcongr
            _ = B ^ 4 := by ring
        have p04 : ψ₁ x ^ 4 ≤ B ^ 4 := by gcongr
        linarith
      rw [hfac]
      have hdiff_nn : 0 ≤ ψ₂ x - ψ₁ x := sub_nonneg.2 (h12 x)
      calc c_K * ((ψ₂ x - ψ₁ x) * (ψ₂ x ^ 4 + ψ₂ x ^ 3 * ψ₁ x + ψ₂ x ^ 2 * ψ₁ x ^ 2 +
              ψ₂ x * ψ₁ x ^ 3 + ψ₁ x ^ 4))
          ≤ c_K * ((ψ₂ x - ψ₁ x) * (5 * B ^ 4)) := by gcongr
        _ = 5 * c_K * B ^ 4 * (ψ₂ x - ψ₁ x) := by ring
    have hlam_eq : Lam * (ψ₂ x - ψ₁ x) =
        (5 * c_K * B ^ 4 + 7 * lichSigMax sigma) * (ψ₂ x - ψ₁ x) := rfl
    have hz_bound : sigma x * ψ₁ x ^ (-7 : ℤ) - sigma x * ψ₂ x ^ (-7 : ℤ) ≤
        7 * lichSigMax sigma * (ψ₂ x - ψ₁ x) :=
      le_trans hz_diff (mul_le_mul_of_nonneg_right h7_le (sub_nonneg.2 (h12 x)))
    change (c_K + rho_loc x + Lam * ψ₁ x - c_K * ψ₁ x ^ 5 + sigma x * ψ₁ x ^ (-7 : ℤ) +
        ∑ e : Fin 12, ψ₁ (x + fccShiftVec e)) ≤
      (c_K + rho_loc x + Lam * ψ₂ x - c_K * ψ₂ x ^ 5 + sigma x * ψ₂ x ^ (-7 : ℤ) +
        ∑ e : Fin 12, ψ₂ (x + fccShiftVec e))
    linarith
  have hstep_ge1 : ∀ x, 1 ≤ lichCMCStep c_K rho_loc sigma (fun _ => 1) x := by
    intro x
    unfold lichCMCStep
    rw [le_div_iff₀ hden_pos]
    simp only [one_pow, _root_.one_zpow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith [hrho x, hsig x]
  have hstep_leB : ∀ x, lichCMCStep c_K rho_loc sigma (fun _ => B) x ≤ B := by
    intro x
    unfold lichCMCStep
    rw [div_le_iff₀ hden_pos]
    have hBz : B ^ (-7 : ℤ) ≤ 1 := by
      have hz : B ^ (-7 : ℤ) = (B ^ 7)⁻¹ := zpow_neg_seven B
      rw [hz]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    have hsigB : sigma x * B ^ (-7 : ℤ) ≤ sigma x := by
      calc sigma x * B ^ (-7 : ℤ) ≤ sigma x * 1 := mul_le_mul_of_nonneg_left hBz (hsig x)
        _ = sigma x := mul_one _
    have hcKB : c_K * B = c_K + lichSrcMax rho_loc sigma := by
      dsimp [B, lichCMCBound]
      field_simp [hcK.ne']
    have hB_le_5 : B ≤ B ^ 5 := by
      have hB4 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
      calc B = B * 1 := (mul_one _).symm
        _ ≤ B * B ^ 4 := mul_le_mul_of_nonneg_left hB4 hB_pos.le
        _ = B ^ 5 := by ring
    have hcKB5 : c_K + lichSrcMax rho_loc sigma ≤ c_K * B ^ 5 := by
      rw [← hcKB]
      exact mul_le_mul_of_nonneg_left hB_le_5 hcK.le
    have hsrcB : c_K + rho_loc x + sigma x * B ^ (-7 : ℤ) ≤ c_K * B ^ 5 :=
      le_trans (by linarith [hsrc_le x]) hcKB5
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change c_K + rho_loc x + Lam * B - c_K * B ^ 5 + sigma x * B ^ (-7 : ℤ) + 12 * B ≤ B * (12 + Lam)
    linarith
  have hiter_props : ∀ n : ℕ,
      (∀ x, 1 ≤ lichCMCIter c_K rho_loc sigma n x ∧ lichCMCIter c_K rho_loc sigma n x ≤ B) ∧
      (∀ x, lichCMCIter c_K rho_loc sigma n x ≤ lichCMCIter c_K rho_loc sigma (n + 1) x) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => ⟨le_rfl, hB1⟩, fun x => hstep_ge1 x⟩
    | succ n ih =>
      refine ⟨fun x => ⟨le_trans (ih.1 x).1 (ih.2 x),
        le_trans (hstep_mono _ _ ih.1 (fun _ => ⟨hB1, le_rfl⟩) (fun y => (ih.1 y).2) x) (hstep_leB x)⟩, ?_⟩
      intro x
      have hnext_bounds : ∀ y, 1 ≤ lichCMCIter c_K rho_loc sigma (n + 1) y ∧
          lichCMCIter c_K rho_loc sigma (n + 1) y ≤ B := fun y =>
        ⟨le_trans (ih.1 y).1 (ih.2 y),
          le_trans (hstep_mono _ _ ih.1 (fun _ => ⟨hB1, le_rfl⟩) (fun z => (ih.1 z).2) y) (hstep_leB y)⟩
      exact hstep_mono _ _ ih.1 hnext_bounds ih.2 x
  have hmono_pt : ∀ x : FCC12, Monotone (fun n => lichCMCIter c_K rho_loc sigma n x) :=
    fun x => monotone_nat_of_le_succ fun n => (hiter_props n).2 x
  have hbdd_pt : ∀ x : FCC12, BddAbove (Set.range (fun n => lichCMCIter c_K rho_loc sigma n x)) :=
    fun x => ⟨B, Set.forall_mem_range.2 fun n => ((hiter_props n).1 x).2⟩
  let ψ : FCC12 → ℝ := fun x => ⨆ n : ℕ, lichCMCIter c_K rho_loc sigma n x
  have hψ_bounds : ∀ x, 1 ≤ ψ x ∧ ψ x ≤ B := fun x =>
    ⟨le_ciSup (hbdd_pt x) 0, ciSup_le fun n => ((hiter_props n).1 x).2⟩
  have htend : ∀ x : FCC12, Tendsto (fun n => lichCMCIter c_K rho_loc sigma n x) atTop (𝓝 (ψ x)) :=
    fun x => tendsto_atTop_ciSup (hmono_pt x) (hbdd_pt x)
  have hψ_step : ∀ x : FCC12, ψ x = lichCMCStep c_K rho_loc sigma ψ x := by
    intro x
    have hL : Tendsto (fun n => lichCMCIter c_K rho_loc sigma (n + 1) x) atTop (𝓝 (ψ x)) :=
      (tendsto_add_atTop_iff_nat 1).2 (htend x)
    have hψ_ne : ψ x ≠ 0 := by linarith [(hψ_bounds x).1]
    have hz_tend : Tendsto (fun n => lichCMCIter c_K rho_loc sigma n x ^ (-7 : ℤ)) atTop
        (𝓝 (ψ x ^ (-7 : ℤ))) := by
      have heq_f : (fun n => lichCMCIter c_K rho_loc sigma n x ^ (-7 : ℤ)) =
          fun n => (lichCMCIter c_K rho_loc sigma n x ^ 7)⁻¹ := by
        ext n
        exact zpow_neg_seven (lichCMCIter c_K rho_loc sigma n x)
      have heq_l : ψ x ^ (-7 : ℤ) = (ψ x ^ 7)⁻¹ := zpow_neg_seven (ψ x)
      rw [heq_f, heq_l]
      exact ((htend x).pow 7).inv₀ (pow_ne_zero 7 hψ_ne)
    have hpow5_tend : Tendsto (fun n => lichCMCIter c_K rho_loc sigma n x ^ 5) atTop (𝓝 (ψ x ^ 5)) :=
      (htend x).pow 5
    have hsum_tend : Tendsto (fun n => ∑ e : Fin 12, lichCMCIter c_K rho_loc sigma n (x + fccShiftVec e))
        atTop (𝓝 (∑ e : Fin 12, ψ (x + fccShiftVec e))) :=
      tendsto_finsetSum Finset.univ fun e _ => htend (x + fccShiftVec e)
    have hnum_tend : Tendsto (fun n => c_K + rho_loc x + Lam * lichCMCIter c_K rho_loc sigma n x -
        c_K * lichCMCIter c_K rho_loc sigma n x ^ 5 +
        sigma x * lichCMCIter c_K rho_loc sigma n x ^ (-7 : ℤ) +
        ∑ e : Fin 12, lichCMCIter c_K rho_loc sigma n (x + fccShiftVec e)) atTop
        (𝓝 (c_K + rho_loc x + Lam * ψ x - c_K * ψ x ^ 5 + sigma x * ψ x ^ (-7 : ℤ) +
          ∑ e : Fin 12, ψ (x + fccShiftVec e))) :=
      ((((((tendsto_const_nhds.add tendsto_const_nhds).add (tendsto_const_nhds.mul (htend x))).sub
        (tendsto_const_nhds.mul hpow5_tend)).add (tendsto_const_nhds.mul hz_tend)).add hsum_tend))
    have hR : Tendsto (fun n => lichCMCStep c_K rho_loc sigma (lichCMCIter c_K rho_loc sigma n) x)
        atTop (𝓝 (lichCMCStep c_K rho_loc sigma ψ x)) :=
      hnum_tend.div_const (12 + Lam)
    have heq_seq : (fun n => lichCMCIter c_K rho_loc sigma (n + 1) x) =
        fun n => lichCMCStep c_K rho_loc sigma (lichCMCIter c_K rho_loc sigma n) x := rfl
    rw [heq_seq] at hL
    exact tendsto_nhds_unique hL hR
  refine ⟨ψ, hψ_bounds, fun x => ?_⟩
  have hx := hψ_step x
  unfold lichCMCStep at hx
  have hmul : ψ x * (12 + Lam) =
      c_K + rho_loc x + Lam * ψ x - c_K * ψ x ^ 5 + sigma x * ψ x ^ (-7 : ℤ) +
        ∑ e : Fin 12, ψ (x + fccShiftVec e) := (eq_div_iff hden_pos.ne').1 hx
  rw [negLapFCC_eq_twelve_sub]
  linarith

private lemma omegaFCC_uv_ceiling :
    (∀ kx ky kz : ℝ, 0 ≤ fccDisp kx ky kz ∧ fccDisp kx ky kz ≤ 4 / 3 ∧ omegaFCC kx ky kz ≤ 2) ∧
    fccDisp Real.pi 0 0 = 4 / 3 ∧
    omegaFCC Real.pi 0 0 = 2 := by
  have hdisp_eq := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  refine ⟨fun kx ky kz => ?_, ?_, ?_⟩
  · have ha : |Real.cos kx| ≤ 1 := Real.abs_cos_le_one kx
    have hb : |Real.cos ky| ≤ 1 := Real.abs_cos_le_one ky
    have hc : |Real.cos kz| ≤ 1 := Real.abs_cos_le_one kz
    rcases abs_le.1 ha with ⟨ha1, ha2⟩
    rcases abs_le.1 hb with ⟨hb1, hb2⟩
    rcases abs_le.1 hc with ⟨hc1, hc2⟩
    have hp_x : 0 ≤ 1 + Real.cos kx := by linarith
    have hp_y : 0 ≤ 1 + Real.cos ky := by linarith
    have hp_z : 0 ≤ 1 + Real.cos kz := by linarith
    have hm_x : 0 ≤ 1 - Real.cos kx := by linarith
    have hm_y : 0 ≤ 1 - Real.cos ky := by linarith
    have hm_z : 0 ≤ 1 - Real.cos kz := by linarith
    have hpos_p : 0 ≤ (1 + Real.cos kx) * (1 + Real.cos ky) * (1 + Real.cos kz) :=
      mul_nonneg (mul_nonneg hp_x hp_y) hp_z
    have hpos_m : 0 ≤ (1 - Real.cos kx) * (1 - Real.cos ky) * (1 - Real.cos kz) :=
      mul_nonneg (mul_nonneg hm_x hm_y) hm_z
    have hlow : -1 ≤ Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz := by
      linarith [add_nonneg hpos_p hpos_m]
    have hupp : Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz ≤ 3 := by
      have p1 : Real.cos kx * Real.cos ky ≤ 1 := by
        calc Real.cos kx * Real.cos ky ≤ |Real.cos kx * Real.cos ky| := le_abs_self _
          _ = |Real.cos kx| * |Real.cos ky| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have p2 : Real.cos kx * Real.cos kz ≤ 1 := by
        calc Real.cos kx * Real.cos kz ≤ |Real.cos kx * Real.cos kz| := le_abs_self _
          _ = |Real.cos kx| * |Real.cos kz| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul ha hc (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have p3 : Real.cos ky * Real.cos kz ≤ 1 := by
        calc Real.cos ky * Real.cos kz ≤ |Real.cos ky * Real.cos kz| := le_abs_self _
          _ = |Real.cos ky| * |Real.cos kz| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul hb hc (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith
    rw [hdisp_eq kx ky kz]
    have hnn : 0 ≤ 1 - (1 / 3 : ℝ) * (Real.cos kx * Real.cos ky +
        Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz) := by linarith
    have h43 : 1 - (1 / 3 : ℝ) * (Real.cos kx * Real.cos ky +
        Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz) ≤ 4 / 3 := by linarith
    refine ⟨hnn, h43, ?_⟩
    unfold omegaFCC
    rw [hdisp_eq kx ky kz]
    calc Real.sqrt (3 * (1 - (1 / 3 : ℝ) * (Real.cos kx * Real.cos ky +
            Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz)))
        ≤ Real.sqrt (3 * (4 / 3 : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by
        rw [show 3 * (4 / 3 : ℝ) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
  · rw [hdisp_eq Real.pi 0 0]; simp; norm_num
  · unfold omegaFCC
    rw [hdisp_eq Real.pi 0 0]
    simp only [Real.cos_pi, Real.cos_zero]
    rw [show 3 * (1 - (1 / 3 : ℝ) * (-1 * 1 + -1 * 1 + 1 * 1)) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)

/-- **Headline Theorem 1 (`Singularities_InteriorSchwarzschildKretschmann_InhomogeneousUCayley_And_FCC12LichnerowiczPDE_CRY180`, `CRY-180` / `WAL-196`, `shape, not a result`):**
Closes all three blockers of Audit BX §3.8:
1. **`4D` Schwarzschild exterior + interior & horizon-regular `gPG4` + cycloid proper infall:**
   - Directly defines `riemann4` and the full `256`-term `kretschmann4` contraction from `(g, gInv, gamma, dgamma)`.
   - For `4D` Schwarzschild `gSchw4 G M x` on BOTH exterior (`x 1 > 2 G M`, `g_00 < 0, g_11 > 0`) AND interior (`0 < x 1 < 2 G M`, `g_00 > 0, g_11 < 0`): verifies `HasDerivAt` for metric and Christoffels in all 4 coordinates, `koszul4 = gammaSchw4`, `einstein4 = 0` (`16` components), `kretschmann4 = 48 G^2 M^2 / R^6 = kretschmannSchw G M R`, and `Tendsto (kretschmannSchw G M) (𝓝[>] 0) atTop`.
   - For `4D` Painleve-Gullstrand `gPG4 G M x` on ALL `x 1 > 0` (including across `x 1 = 2 G M` where `det(gPG4) = -(x 1)^4 sin^2 theta != 0`): verifies `HasDerivAt` for metric and Christoffels, `koszul4 = gammaPG4`, `einstein4 = 0`, `kretschmann4 = 48 G^2 M^2 / R^6` (finite `3 / (4 G^4 M^4)` at `R = 2 G M`), and cycloid collapse `R_cycloid R_0 pi = 0` at finite proper infall time `tau_fall = (pi / 2) R_0^{3/2} / sqrt(2 G M)`.
2. **Inhomogeneous `U_Cayley dt (H_PG v)` across `r = 0`, `P_WH`, Bloch dispersion, & `WAL-125` vs `WAL-091`:**
   - For ANY `N : Nat`, `dt : R`, and ANY inhomogeneous profile `v : Fin N -> R` (including transonic `|v x| > 1` cores and two-sided antisymmetric wormhole `v (Fin.rev x) = -v x`): `U_Cayley dt (H_PG v)` is unitary, conserves `cNormSq (psiPGOrbit dt v psi_0 t) = cNormSq psi_0`, and enforces universal local norm ceiling `siteDensityPG (psiPGOrbit dt v psi_0 t) x <= 1` for every `t : Nat` and `x : Fin N` (zero `r = 0` blowup).
   - `P_WH N` intertwines `psiPGOrbit dt v` and flips `siteDensityPG` across `x <-> Fin.rev x`; `H_PG` interior plane waves reduce to `H_PG_bloch v k` with exact real branches `v sin k +- 2 |sin(k/2)|` (`= omegaPlus v (W_2 1) k`) and `HasDerivAt` group velocity `v cos k +- cos(k/2)` on `(0, pi)`; contrasted with the imported static isotropic walk `U_walk3` whose dispersion relation `sin^2(E/2) = lapseIso^2 sin^2(k/2)` has no real `k` solution inside `(horizonIso, rTurnIso)` (`lapseIso r_H = 0`) vs stationary PG transonic unitarity.
3. **`864`-site `FCC12` nonlinear discrete Lichnerowicz PDE (`p = -7` & CMC `psi^5`) & UV bound:**
   - `Fintype.card FCC12 = 864`. For ANY `m != 0`, `c_K > 0`, and ANY nonnegative `rho_loc, sigma : FCC12 -> R`, BOTH the screened equation `(-lapFCC psi) x + m^2 psi x = m^2 + rho_loc x + sigma x * (psi x)^(-7)` AND the CMC equation `(-lapFCC psi) x + c_K (psi x)^5 = c_K + rho_loc x + sigma x * (psi x)^(-7)` possess a UNIQUE strictly positive solution on all `864` sites (monotone Picard iteration + Discrete Maximum Principle), globally bounded by `1 <= psi x <= B` (zero `r = 0` divergence), paired with `fccDisp <= 4/3` and `omegaFCC <= 2`. -/
theorem Singularities_InteriorSchwarzschildKretschmann_InhomogeneousUCayley_And_FCC12LichnerowiczPDE_CRY180 :
    (∀ (G M : ℝ) (x : Fin 4 → ℝ), 0 < G → 0 < M → 0 < x 1 → fSchw G M (x 1) ≠ 0 → Real.sin (x 2) ≠ 0 →
      (∀ mu a b : Fin 4, HasDerivAt (fun s => gSchw4 G M (update4 x mu s) a b) (dgSchw4 G M x mu a b) (x mu)) ∧
      (∀ p lam a b : Fin 4, HasDerivAt (fun s => gammaSchw4 G M (update4 x p s) lam a b)
        (dgammaSchw4 G M x p lam a b) (x p)) ∧
      gSchw4 G M x * gSchw4Inv G M x = 1 ∧
      (∀ lam mu nu : Fin 4,
        koszul4 (gSchw4Inv G M x) (dgSchw4 G M x) lam mu nu = gammaSchw4 G M x lam mu nu) ∧
      (2 * G * M < x 1 → gSchw4 G M x 0 0 < 0 ∧ 0 < gSchw4 G M x 1 1) ∧
      (x 1 < 2 * G * M → 0 < gSchw4 G M x 0 0 ∧ gSchw4 G M x 1 1 < 0) ∧
      (∀ mu nu : Fin 4,
        einstein4 (gSchw4 G M x) (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) mu nu = 0) ∧
      kretschmann4 (gSchw4 G M x) (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) =
        48 * G ^ 2 * M ^ 2 / x 1 ^ 6 ∧
      kretschmann4 (gSchw4 G M x) (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) =
        kretschmannSchw G M (x 1)) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      Tendsto (kretschmannSchw G M) (𝓝[>] 0) atTop) ∧
    (∀ (G M : ℝ) (x : Fin 4 → ℝ), 0 < G → 0 < M → 0 < x 1 → Real.sin (x 2) ≠ 0 →
      (∀ mu a b : Fin 4, HasDerivAt (fun s => gPG4 G M (update4 x mu s) a b) (dgPG4 G M x mu a b) (x mu)) ∧
      (∀ p lam a b : Fin 4, HasDerivAt (fun s => gammaPG4 G M (update4 x p s) lam a b)
        (dgammaPG4 G M x p lam a b) (x p)) ∧
      gPG4 G M x * gPG4Inv G M x = 1 ∧
      (gPG4 G M x).det = -((x 1) ^ 4 * Real.sin (x 2) ^ 2) ∧
      (gPG4 G M x).det ≠ 0 ∧
      (∀ lam mu nu : Fin 4,
        koszul4 (gPG4Inv G M x) (dgPG4 G M x) lam mu nu = gammaPG4 G M x lam mu nu) ∧
      (∀ mu nu : Fin 4,
        einstein4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) mu nu = 0) ∧
      kretschmann4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) =
        48 * G ^ 2 * M ^ 2 / x 1 ^ 6 ∧
      (x 1 = 2 * G * M →
        kretschmann4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) =
          3 / (4 * (G * M) ^ 4))) ∧
    (∀ G M R0 : ℝ, 0 < G → 0 < M → 0 < R0 →
      R_cycloid R0 0 = R0 ∧
      R_cycloid R0 Real.pi = 0 ∧
      tau_cycloid G M R0 0 = 0 ∧
      tau_cycloid G M R0 Real.pi = tau_fall G M R0 ∧
      0 < tau_fall G M R0 ∧
      ∀ eta : ℝ,
        HasDerivAt (R_cycloid R0) (-(R0 / 2) * Real.sin eta) eta ∧
        HasDerivAt (tau_cycloid G M R0)
          ((R0 * Real.sqrt R0 / Real.sqrt (8 * G * M)) * (1 + Real.cos eta)) eta ∧
        (0 < eta → eta < Real.pi →
          0 < R_cycloid R0 eta ∧
          (-(R0 / 2) * Real.sin eta) ^ 2 /
            ((R0 * Real.sqrt R0 / Real.sqrt (8 * G * M)) * (1 + Real.cos eta)) ^ 2 =
            2 * G * M / R_cycloid R0 eta - 2 * G * M / R0)) ∧
    ((∀ (N : ℕ) (dt : ℝ) (v : Fin N → ℝ) (ψ₀ : Fin N × Fin 2 → ℂ),
      U_Cayley dt (H_PG v) * (U_Cayley dt (H_PG v))ᴴ = 1 ∧
      (U_Cayley dt (H_PG v))ᴴ * U_Cayley dt (H_PG v) = 1 ∧
      (∀ t : ℕ, cNormSq (psiPGOrbit dt v ψ₀ t) = cNormSq ψ₀) ∧
      (cNormSq ψ₀ ≤ 1 → ∀ (t : ℕ) (x : Fin N), siteDensityPG (psiPGOrbit dt v ψ₀ t) x ≤ 1) ∧
      ((∀ x : Fin N, v (Fin.rev x) = -v x) → ∀ (t : ℕ) (x : Fin N),
        P_WH N *ᵥ psiPGOrbit dt v ψ₀ t = psiPGOrbit dt v (P_WH N *ᵥ ψ₀) t ∧
        siteDensityPG (P_WH N *ᵥ psiPGOrbit dt v ψ₀ t) x =
          siteDensityPG (psiPGOrbit dt v ψ₀ t) (Fin.rev x))) ∧
      (∀ (N : ℕ) (v k : ℝ) (u : Fin 2 → ℂ) (x : Fin N) (a : Fin 2),
        0 < x.val → x.val + 1 < N →
        (H_PG (fun _ => v) *ᵥ (fun p => Complex.exp (Complex.I * ((p.1.val : ℝ) * k : ℂ)) * u p.2))
          (x, a) = Complex.exp (Complex.I * ((x.val : ℝ) * k : ℂ)) * (H_PG_bloch v k *ᵥ u) a) ∧
      (∀ v k : ℝ,
        eigPGPlus v k = omegaPlus v (W_2 1) k ∧
        (H_PG_bloch v k - (eigPGPlus v k : ℂ) • 1).det = 0 ∧
        (H_PG_bloch v k - (eigPGMinus v k : ℂ) • 1).det = 0 ∧
        (0 < k → k < Real.pi →
          HasDerivAt (eigPGPlus v) (v * Real.cos k + Real.cos (k / 2)) k ∧
          HasDerivAt (eigPGMinus v) (v * Real.cos k - Real.cos (k / 2)) k)) ∧
      (∀ G M E : ℝ, 0 < G → 0 < M → 0 < |Real.sin (E / 2)| → |Real.sin (E / 2)| < 1 →
        SchwarzschildAndEinstein.lapseIso G M (SchwarzschildAndEinstein.horizonIso G M) = 0 ∧
        SchwarzschildAndEinstein.horizonIso G M < rTurnIso G M |Real.sin (E / 2)| ∧
        ∀ r : ℝ, SchwarzschildAndEinstein.horizonIso G M < r → r < rTurnIso G M |Real.sin (E / 2)| →
          ∀ k : ℝ, Real.sin (E / 2) ^ 2 ≠ SchwarzschildAndEinstein.lapseIso G M r ^ 2 * Real.sin (k / 2) ^ 2)) ∧
    (Fintype.card FCC12 = 864 ∧
      (∀ (m : ℝ) (rho_loc sigma : FCC12 → ℝ), m ≠ 0 →
        (∀ x : FCC12, 0 ≤ rho_loc x) → (∀ x : FCC12, 0 ≤ sigma x) →
        (∃! ψ : FCC12 → ℝ, (∀ x : FCC12, 0 < ψ x) ∧
          (∀ x : FCC12, (-lapFCC ψ) x + m ^ 2 * ψ x = m ^ 2 + rho_loc x + sigma x * ψ x ^ (-7 : ℤ))) ∧
        (∀ ψ : FCC12 → ℝ, (∀ x : FCC12, 0 < ψ x) →
          (∀ x : FCC12, (-lapFCC ψ) x + m ^ 2 * ψ x = m ^ 2 + rho_loc x + sigma x * ψ x ^ (-7 : ℤ)) →
          ∀ x : FCC12, 1 ≤ ψ x ∧ ψ x ≤ lichBound m rho_loc sigma)) ∧
      (∀ (c_K : ℝ) (rho_loc sigma : FCC12 → ℝ), 0 < c_K →
        (∀ x : FCC12, 0 ≤ rho_loc x) → (∀ x : FCC12, 0 ≤ sigma x) →
        (∃! ψ : FCC12 → ℝ, (∀ x : FCC12, 0 < ψ x) ∧
          (∀ x : FCC12, (-lapFCC ψ) x + c_K * ψ x ^ 5 = c_K + rho_loc x + sigma x * ψ x ^ (-7 : ℤ))) ∧
        (∀ ψ : FCC12 → ℝ, (∀ x : FCC12, 0 < ψ x) →
          (∀ x : FCC12, (-lapFCC ψ) x + c_K * ψ x ^ 5 = c_K + rho_loc x + sigma x * ψ x ^ (-7 : ℤ)) →
          ∀ x : FCC12, 1 ≤ ψ x ∧ ψ x ≤ lichCMCBound c_K rho_loc sigma)) ∧
      ((∀ kx ky kz : ℝ, 0 ≤ fccDisp kx ky kz ∧ fccDisp kx ky kz ≤ 4 / 3 ∧ omegaFCC kx ky kz ≤ 2) ∧
        omegaFCC Real.pi 0 0 = 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G M x hG hM hx1 hf hs
    have hinv := gSchw4_mul_inv hx1.ne' hf hs
    have hkos : ∀ lam mu nu : Fin 4,
        koszul4 (gSchw4Inv G M x) (dgSchw4 G M x) lam mu nu = gammaSchw4 G M x lam mu nu :=
      koszul4_gSchw4_eq hx1.ne' hf hs
    have hExt : 2 * G * M < x 1 → gSchw4 G M x 0 0 < 0 ∧ 0 < gSchw4 G M x 1 1 := by
      intro hgt
      have hf_pos : 0 < fSchw G M (x 1) := by
        unfold fSchw; rw [sub_pos, div_lt_one hx1]; exact hgt
      simp only [gSchw4, gSphTD4, Matrix.diagonal_apply, ↓reduceIte]
      exact ⟨neg_lt_zero.2 hf_pos, inv_pos.2 hf_pos⟩
    have hInt : x 1 < 2 * G * M → 0 < gSchw4 G M x 0 0 ∧ gSchw4 G M x 1 1 < 0 := by
      intro hlt
      have hf_neg : fSchw G M (x 1) < 0 := by
        unfold fSchw; rw [sub_neg, one_lt_div hx1]; exact hlt
      simp only [gSchw4, gSphTD4, Matrix.diagonal_apply, ↓reduceIte]
      exact ⟨neg_pos.2 hf_neg, inv_lt_zero.2 hf_neg⟩
    have hk := kretschmann4_gSchw4_eq hx1.ne' hf hs
    refine ⟨fun mu a b => dgSchw4_hasDerivAt hx1.ne' hf mu a b,
      fun p lam a b => dgammaSchw4_hasDerivAt hx1.ne' hf hs p lam a b,
      hinv, hkos, hExt, hInt,
      fun mu nu => einstein4_gSchw4_zero hx1.ne' hf hs mu nu, hk, ?_⟩
    rw [hk]
    simp [kretschmannSchw]
    ring
  · intro G M hG hM
    exact HorizonInversionAndLatticeTurnaround_EinsteinRosen_E1BlochReflection_And_LichnerowiczFold.2.1
      G M hG hM
  · intro G M x hG hM hx1 hs
    have hdet := gPG4_det_formula (G := G) (M := M) x
    have hdet_ne : (gPG4 G M x).det ≠ 0 := by
      rw [hdet]
      exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 4 hx1.ne') (pow_ne_zero 2 hs))
    have hk := kretschmann4_gPG4_eq hG hM hx1 hs
    refine ⟨fun mu a b => dgPG4_hasDerivAt hG hM hx1 mu a b,
      fun p lam a b => dgammaPG4_hasDerivAt hG hM hx1 hs p lam a b,
      gPG4_mul_inv hx1.ne' hs, hdet, hdet_ne,
      koszul4_gPG4_eq hx1.ne' hs,
      einstein4_gPG4_zero hG hM hx1 hs, hk, ?_⟩
    intro hhor
    rw [hk, hhor]
    field_simp [hG.ne', hM.ne']
    ring
  · intro G M R0 hG hM hR0
    exact cycloid_infall_laws hG hM hR0
  · intro N dt v ψ₀
    have hU := UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 N dt v
    have hO := psiPGOrbit_laws dt v ψ₀
    refine ⟨hU.2.1, hU.2.2.1, hO.1, fun hn t x => (hO.2 hn t x).1, fun hodd t x => ?_⟩
    have hc := psiPGOrbit_pWH_commute dt v hodd ψ₀ t
    exact ⟨hc, siteDensityPG_pWH _ x⟩
  · exact fun N v k u x a hx0 hxN => H_PG_bloch_interior_eigen N v k u x hx0 hxN a
  · intro v k
    have hel := eigPG_laws v k
    exact ⟨hel.1, hel.2.1, hel.2.2.1, fun h0 hpi =>
      ⟨(hel.2.2.2 h0 hpi).1, (hel.2.2.2 h0 hpi).2.1⟩⟩
  · intro G M E hG hM hE0 hE1
    have hH := HorizonInversionAndLatticeTurnaround_EinsteinRosen_E1BlochReflection_And_LichnerowiczFold.2.2.2.1
      G M E hG hM hE0 hE1
    have hl0 : SchwarzschildAndEinstein.lapseIso G M (SchwarzschildAndEinstein.horizonIso G M) = 0 := by
      unfold SchwarzschildAndEinstein.lapseIso SchwarzschildAndEinstein.horizonIso
      field_simp [hG.ne', hM.ne']
      ring
    exact ⟨hl0, hH.1, hH.2.2⟩
  · have hcard : Fintype.card FCC12 = 864 :=
      FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1.1
    refine ⟨hcard, ?_, ?_, ?_⟩
    · intro m rho_loc sigma hm hrho hsig
      obtain ⟨ψ0, hψ0_b, hψ0_eq⟩ := lich_screened_exists_and_bounds hm hrho hsig
      have hpos0 : ∀ x, 0 < ψ0 x := fun x => by linarith [(hψ0_b x).1]
      refine ⟨⟨ψ0, ⟨hpos0, hψ0_eq⟩, fun ψ' ⟨hpos', heq'⟩ =>
        lich_screened_unique hm hsig hpos' hpos0 heq' hψ0_eq⟩, ?_⟩
      intro ψ hpos heq x
      have heq0 : ψ = ψ0 := lich_screened_unique hm hsig hpos hpos0 heq hψ0_eq
      rw [heq0]
      exact hψ0_b x
    · intro c_K rho_loc sigma hcK hrho hsig
      obtain ⟨ψ0, hψ0_b, hψ0_eq⟩ := lich_cmc_exists_and_bounds hcK hrho hsig
      have hpos0 : ∀ x, 0 < ψ0 x := fun x => by linarith [(hψ0_b x).1]
      refine ⟨⟨ψ0, ⟨hpos0, hψ0_eq⟩, fun ψ' ⟨hpos', heq'⟩ =>
        lich_cmc_unique hcK hsig hpos' hpos0 heq' hψ0_eq⟩, ?_⟩
      intro ψ hpos heq x
      have heq0 : ψ = ψ0 := lich_cmc_unique hcK hsig hpos hpos0 heq hψ0_eq
      rw [heq0]
      exact hψ0_b x
    · have huv := omegaFCC_uv_ceiling
      exact ⟨huv.1, huv.2.2⟩

/-! ## §4. General `4D` Contracted Bianchi Identity (`nabla^mu G_{mu nu} = 0`) & Exact `3+1` ADM Constraints (`CRY-143`) -/

/-- Covariant derivative `(nabla_rho T)_{mu nu}` of a covariant `2`-tensor `T_{mu nu}` given its
coordinate partials `dT rho mu nu`. -/
noncomputable def covDeriv2Down4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (T : Matrix (Fin 4) (Fin 4) ℝ) (dT : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (rho mu nu : Fin 4) : ℝ :=
  dT rho mu nu - ∑ lam : Fin 4, gamma lam rho mu * T lam nu -
    ∑ lam : Fin 4, gamma lam rho nu * T mu lam

/-- Covariant divergence `(nabla^mu T_{mu nu}) = sum_{alpha rho} gInv^{alpha rho} (nabla_alpha T)_{rho nu}`. -/
noncomputable def divCov2Down4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (T : Matrix (Fin 4) (Fin 4) ℝ) (dT : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (nu : Fin 4) : ℝ :=
  ∑ alpha : Fin 4, ∑ rho : Fin 4, gInv alpha rho * covDeriv2Down4 gamma T dT alpha rho nu

/-- Coordinate partial derivative `d_p g^{a b} = -(gInv * d_p g * gInv)^{a b}` for invertible `g`. -/
noncomputable def dgInvOfDg (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  -(gInv * dg p * gInv)

/-- Second coordinate partial derivative `d_p d_q g^{a b}` from `(gInv, dg, d2g)`. -/
noncomputable def d2gInvOfD2g (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  -(dgInvOfDg gInv dg q * dg p * gInv + gInv * d2g p q * gInv +
    gInv * dg p * dgInvOfDg gInv dg q)

/-- First coordinate partial derivative `d_p (koszul4 gInv dg lam mu nu)` from `(gInv, dg, d2g)`. -/
noncomputable def dkoszul4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (p lam mu nu : Fin 4) : ℝ :=
  let dgI := dgInvOfDg gInv dg p
  (1 / 2 : ℝ) * ∑ rho : Fin 4,
    (dgI lam rho * (dg mu nu rho + dg nu mu rho - dg rho mu nu) +
      gInv lam rho * (d2g p mu nu rho + d2g p nu mu rho - d2g p rho mu nu))

/-- Second coordinate partial derivative `d_p d_q (koszul4 gInv dg lam mu nu)` from `(gInv, dg, d2g, d3g)`. -/
noncomputable def d2koszul4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d3g : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (p q lam mu nu : Fin 4) : ℝ :=
  let dgIp := dgInvOfDg gInv dg p
  let dgIq := dgInvOfDg gInv dg q
  let d2gI := d2gInvOfD2g gInv dg d2g p q
  (1 / 2 : ℝ) * ∑ rho : Fin 4,
    (d2gI lam rho * (dg mu nu rho + dg nu mu rho - dg rho mu nu) +
      dgIq lam rho * (d2g p mu nu rho + d2g p nu mu rho - d2g p rho mu nu) +
      dgIp lam rho * (d2g q mu nu rho + d2g q nu mu rho - d2g q rho mu nu) +
      gInv lam rho * (d3g p q mu nu rho + d3g p q nu mu rho - d3g p q rho mu nu))

/-- Coordinate partial derivative `d_p R^rho_{sig mu nu}` from `(gamma, dgamma, d2gamma)`. -/
noncomputable def dRiemann4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (p rho sig mu nu : Fin 4) : ℝ :=
  d2gamma p mu rho nu sig - d2gamma p nu rho mu sig +
    ∑ lam : Fin 4,
      (dgamma p rho mu lam * gamma lam nu sig + gamma rho mu lam * dgamma p lam nu sig -
        dgamma p rho nu lam * gamma lam mu sig - gamma rho nu lam * dgamma p lam mu sig)

/-- Full covariant derivative `(nabla_p R)^rho_{sig mu nu}` of the `4D` Riemann tensor. -/
noncomputable def covDerivRiem4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (p rho sig mu nu : Fin 4) : ℝ :=
  dRiemann4 gamma dgamma d2gamma p rho sig mu nu +
    ∑ lam : Fin 4, gamma rho p lam * riemann4 gamma dgamma lam sig mu nu -
    ∑ lam : Fin 4, gamma lam p sig * riemann4 gamma dgamma rho lam mu nu -
    ∑ lam : Fin 4, gamma lam p mu * riemann4 gamma dgamma rho sig lam nu -
    ∑ lam : Fin 4, gamma lam p nu * riemann4 gamma dgamma rho sig mu lam

/-- Coordinate partial derivative `d_p (ricci4 gamma dgamma mu nu)` from `(gamma, dgamma, d2gamma)`. -/
noncomputable def dricci4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (p mu nu : Fin 4) : ℝ :=
  ∑ lam : Fin 4, dRiemann4 gamma dgamma d2gamma p lam mu lam nu

/-- Coordinate partial derivative `d_p (ricciScalar4 gInv R)` from `(gInv, dgInv, R, dR)`. -/
noncomputable def dricciScalar4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dgInv : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (R : Fin 4 → Fin 4 → ℝ) (dR : Fin 4 → Fin 4 → Fin 4 → ℝ) (p : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, (dgInv p a b * R a b + gInv a b * dR p a b)

/-- Coordinate partial derivative `d_p (einstein4 g gInv gamma dgamma mu nu)`. -/
noncomputable def deinstein4 (g gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg dgInv : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (p mu nu : Fin 4) : ℝ :=
  let R := ricci4 gamma dgamma
  let dR := dricci4 gamma dgamma d2gamma
  dR p mu nu - (1 / 2 : ℝ) * (dg p mu nu * ricciScalar4 gInv R +
    g mu nu * dricciScalar4 gInv dgInv R dR p)

private lemma mul_left_eq_one_of_sym {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (hAB : A * B = 1) :
    B * A = 1 := by
  have hAt : Aᵀ = A := by ext i j; exact hA j i
  have hBt : Bᵀ = B := by ext i j; exact hB j i
  have ht := congrArg Matrix.transpose hAB
  rw [Matrix.transpose_mul, Matrix.transpose_one, hAt, hBt] at ht
  exact ht

private lemma sum_kron_left {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hAB : A * B = 1) (f : n → ℝ) (i : n) :
    (∑ j : n, (∑ k : n, A i k * B k j) * f j) = f i := by
  have hrow : ∀ j : n, (∑ k : n, A i k * B k j) = if i = j then 1 else 0 := by
    intro j
    have hij := congrFun (congrFun hAB i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using hij
  simp_rw [hrow]
  simp

private lemma sum_kron_right {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hAB : A * B = 1) (f : n → ℝ) (j : n) :
    (∑ i : n, (∑ k : n, A i k * B k j) * f i) = f j := by
  have hcol : ∀ i : n, (∑ k : n, A i k * B k j) = if j = i then 1 else 0 := by
    intro i
    have hij := congrFun (congrFun hAB i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using hij
  simp_rw [hcol]
  simp

private lemma ricci4_eq_sum_riemann4 {gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hgsym : ∀ l a b : Fin 4, gamma l a b = gamma l b a)
    (hdgsym : ∀ p l a b : Fin 4, dgamma p l a b = dgamma p l b a) (mu nu : Fin 4) :
    ricci4 gamma dgamma mu nu = ∑ lam : Fin 4, riemann4 gamma dgamma lam mu lam nu := by
  unfold ricci4 riemann4
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [hdgsym lam lam nu mu, hdgsym nu lam lam mu]
  have hs1 : (∑ sig : Fin 4, gamma lam lam sig * gamma sig mu nu) =
      ∑ sig : Fin 4, gamma lam lam sig * gamma sig nu mu := by
    refine Finset.sum_congr rfl fun sig _ => ?_
    rw [hgsym sig mu nu]
  have hs2 : (∑ sig : Fin 4, gamma lam nu sig * gamma sig mu lam) =
      ∑ sig : Fin 4, gamma lam nu sig * gamma sig lam mu := by
    refine Finset.sum_congr rfl fun sig _ => ?_
    rw [hgsym sig mu lam]
  rw [hs1, hs2, add_sub_assoc, ← Finset.sum_sub_distrib]

private lemma dricci4_eq_sum_dRiemann4 {gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hgsym : ∀ l a b : Fin 4, gamma l a b = gamma l b a)
    (hdgsym : ∀ p l a b : Fin 4, dgamma p l a b = dgamma p l b a)
    (hd2gsym : ∀ p q l a b : Fin 4, d2gamma p q l a b = d2gamma p q l b a) (p mu nu : Fin 4) :
    dricci4 gamma dgamma d2gamma p mu nu =
      ∑ lam : Fin 4,
        (d2gamma p lam lam mu nu - d2gamma p nu lam mu lam +
          ∑ sig : Fin 4,
            (dgamma p lam lam sig * gamma sig mu nu + gamma lam lam sig * dgamma p sig mu nu -
              dgamma p lam nu sig * gamma sig mu lam - gamma lam nu sig * dgamma p sig mu lam)) := by
  unfold dricci4 dRiemann4
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [hd2gsym p lam lam nu mu, hd2gsym p nu lam lam mu]
  have hs : (∑ sig : Fin 4,
      (dgamma p lam lam sig * gamma sig nu mu + gamma lam lam sig * dgamma p sig nu mu -
        dgamma p lam nu sig * gamma sig lam mu - gamma lam nu sig * dgamma p sig lam mu)) =
      ∑ sig : Fin 4,
        (dgamma p lam lam sig * gamma sig mu nu + gamma lam lam sig * dgamma p sig mu nu -
          dgamma p lam nu sig * gamma sig mu lam - gamma lam nu sig * dgamma p sig mu lam) := by
    refine Finset.sum_congr rfl fun sig _ => ?_
    rw [hgsym sig nu mu, hdgsym p sig nu mu, hgsym sig lam mu, hdgsym p sig lam mu]
  rw [hs]

private lemma covDeriv_g_zero {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hinv : g * gInv = 1)
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a) (p a b : Fin 4) :
    dg p a b = ∑ l : Fin 4, (g l b * koszul4 gInv dg l p a + g a l * koszul4 gInv dg l p b) := by
  let gam := koszul4 gInv dg
  have ht1 : (∑ l : Fin 4, g l b * gam l p a) =
      (1 / 2 : ℝ) * (dg p a b + dg a p b - dg b p a) := by
    change (∑ l : Fin 4, g l b * ((1 / 2 : ℝ) * ∑ r : Fin 4,
      gInv l r * (dg p a r + dg a p r - dg r p a))) = _
    simp only [Finset.mul_sum]
    have hswap : (∑ l : Fin 4, ∑ r : Fin 4, g l b * ((1 / 2 : ℝ) * (gInv l r * (dg p a r + dg a p r - dg r p a)))) =
        (1 / 2 : ℝ) * ∑ r : Fin 4, (∑ l : Fin 4, g b l * gInv l r) * (dg p a r + dg a p r - dg r p a) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hg_sym l b]; ring
    rw [hswap, sum_kron_left hinv (fun r => dg p a r + dg a p r - dg r p a) b]
  have ht2 : (∑ l : Fin 4, g a l * gam l p b) =
      (1 / 2 : ℝ) * (dg p b a + dg b p a - dg a p b) := by
    change (∑ l : Fin 4, g a l * ((1 / 2 : ℝ) * ∑ r : Fin 4,
      gInv l r * (dg p b r + dg b p r - dg r p b))) = _
    simp only [Finset.mul_sum]
    have hswap : (∑ l : Fin 4, ∑ r : Fin 4, g a l * ((1 / 2 : ℝ) * (gInv l r * (dg p b r + dg b p r - dg r p b)))) =
        (1 / 2 : ℝ) * ∑ r : Fin 4, (∑ l : Fin 4, g a l * gInv l r) * (dg p b r + dg b p r - dg r p b) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hswap, sum_kron_left hinv (fun r => dg p b r + dg b p r - dg r p b) a]
  rw [Finset.sum_add_distrib, ht1, ht2, hdg_sym p b a]
  ring

private lemma covDeriv_gInv_zero {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hgInv_sym : ∀ a b : Fin 4, gInv a b = gInv b a)
    (hinv : g * gInv = 1) (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a) (p a b : Fin 4) :
    dgInvOfDg gInv dg p a b + ∑ l : Fin 4, koszul4 gInv dg a p l * gInv l b +
      ∑ l : Fin 4, koszul4 gInv dg b p l * gInv a l = 0 := by
  have hinvL : gInv * g = 1 := mul_left_eq_one_of_sym hg_sym hgInv_sym hinv
  let gam := koszul4 gInv dg
  have hdgI : dgInvOfDg gInv dg p a b =
      -∑ i : Fin 4, ∑ j : Fin 4, gInv a i * dg p i j * gInv j b := by
    simp only [dgInvOfDg, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
  have hsub : (∑ i : Fin 4, ∑ j : Fin 4, gInv a i * dg p i j * gInv j b) =
      (∑ l : Fin 4, gam a p l * gInv l b) + (∑ l : Fin 4, gam b p l * gInv a l) := by
    have heq : (∑ i : Fin 4, ∑ j : Fin 4, gInv a i * dg p i j * gInv j b) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          (gInv a i * g l j * gInv j b * gam l p i + gInv a i * g i l * gInv j b * gam l p j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [covDeriv_g_zero hg_sym hinv hdg_sym p i j, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [heq]
    simp_rw [Finset.sum_add_distrib]
    have hp1 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, gInv a i * g l j * gInv j b * gam l p i) =
        ∑ l : Fin 4, gam b p l * gInv a l := by
      rw [Finset.sum_comm]
      have hmid : (∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, gInv a i * g l j * gInv j b * gam l p i) =
          ∑ i : Fin 4, gInv a i * ∑ l : Fin 4, (∑ j : Fin 4, g l j * gInv j b) * gam l p i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmid]
      simp_rw [sum_kron_right hinv]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hp2 : (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, gInv a i * g i l * gInv j b * gam l p j) =
        ∑ l : Fin 4, gam a p l * gInv l b := by
      have hmid : (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, gInv a i * g i l * gInv j b * gam l p j) =
          ∑ j : Fin 4, gInv j b * ∑ l : Fin 4, (∑ i : Fin 4, gInv a i * g i l) * gam l p j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmid]
      simp_rw [sum_kron_left hinvL]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hp1, hp2, add_comm]
  rw [hdgI, hsub]
  ring

private lemma koszul_sym_23 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a) (l a b : Fin 4) :
    koszul4 gInv dg l a b = koszul4 gInv dg l b a := by
  dsimp only [koszul4]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hdg_sym r a b]
  ring

private lemma dkoszul4_sym_34 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a) (p l a b : Fin 4) :
    dkoszul4 gInv dg d2g p l a b = dkoszul4 gInv dg d2g p l b a := by
  dsimp only [dkoszul4]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hdg_sym r a b, hd2g_sym p r a b]
  ring

private lemma d2gInvOfD2g_comm {gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hd2g_comm : ∀ p q a b : Fin 4, d2g p q a b = d2g q p a b) (p q : Fin 4) :
    d2gInvOfD2g gInv dg d2g p q = d2gInvOfD2g gInv dg d2g q p := by
  have hd : d2g p q = d2g q p := by ext a b; exact hd2g_comm p q a b
  unfold d2gInvOfD2g dgInvOfDg
  rw [hd]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

private lemma d2koszul4_comm {gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d3g : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hd2g_comm : ∀ p q a b : Fin 4, d2g p q a b = d2g q p a b)
    (hd3g_comm12 : ∀ p q r a b : Fin 4, d3g p q r a b = d3g q p r a b)
    (p q l a b : Fin 4) :
    d2koszul4 gInv dg d2g d3g p q l a b = d2koszul4 gInv dg d2g d3g q p l a b := by
  dsimp only [d2koszul4]
  rw [d2gInvOfD2g_comm hd2g_comm p q]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hd3g_comm12 p q a b r, hd3g_comm12 p q b a r, hd3g_comm12 p q r a b]
  ring

private lemma d2koszul4_sym_45 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d3g : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a)
    (hd3g_sym : ∀ r p q a b : Fin 4, d3g r p q a b = d3g r p q b a) (p q l a b : Fin 4) :
    d2koszul4 gInv dg d2g d3g p q l a b = d2koszul4 gInv dg d2g d3g p q l b a := by
  dsimp only [d2koszul4]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hdg_sym r a b, hd2g_sym p r a b, hd2g_sym q r a b, hd3g_sym p q r a b]
  ring

private lemma d_mul_gInv_zero {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} (hinv : g * gInv = 1)
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (p l r : Fin 4) :
    (∑ s : Fin 4, g s l * dgInvOfDg gInv dg p s r) =
      -(∑ s : Fin 4, dg p s l * gInv s r) := by
  have h1 : g * dgInvOfDg gInv dg p = -(dg p * gInv) := by
    unfold dgInvOfDg
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hij := congrFun (congrFun h1 l) r
  simp only [Matrix.mul_apply, Matrix.neg_apply] at hij
  have hs1 : (∑ s : Fin 4, g s l * dgInvOfDg gInv dg p s r) =
      ∑ s : Fin 4, g l s * dgInvOfDg gInv dg p s r :=
    Finset.sum_congr rfl fun s _ => by rw [hg_sym s l]
  have hs2 : (∑ s : Fin 4, dg p s l * gInv s r) =
      ∑ s : Fin 4, dg p l s * gInv s r :=
    Finset.sum_congr rfl fun s _ => by rw [hdg_sym p s l]
  rw [hs1, hs2]
  exact hij

private lemma d2g_from_koszul_sym {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hinv : g * gInv = 1)
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a) (p q a b : Fin 4) :
    d2g p q a b = ∑ l : Fin 4,
      (dg p l b * koszul4 gInv dg l q a + g l b * dkoszul4 gInv dg d2g p l q a +
       dg p a l * koszul4 gInv dg l q b + g a l * dkoszul4 gInv dg d2g p l q b) := by
  let gam := koszul4 gInv dg
  let dgam := dkoszul4 gInv dg d2g
  have hhalf : ∀ a' b' : Fin 4,
      (∑ l : Fin 4, (dg p l b' * gam l q a' + g l b' * dgam p l q a')) =
        (1 / 2 : ℝ) * (d2g p q a' b' + d2g p a' q b' - d2g p b' q a') := by
    intro a' b'
    have hex_term : ∀ l : Fin 4, g l b' * dgam p l q a' =
        (∑ r : Fin 4, (1 / 2 : ℝ) * (g l b' * dgInvOfDg gInv dg p l r) *
          (dg q a' r + dg a' q r - dg r q a')) +
        (∑ r : Fin 4, (1 / 2 : ℝ) * (g b' l * gInv l r) *
          (d2g p q a' r + d2g p a' q r - d2g p r q a')) := by
      intro l
      simp only [dgam, dkoszul4, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hg_sym l b']
      ring
    have hex : (∑ l : Fin 4, g l b' * dgam p l q a') =
        (1 / 2 : ℝ) * ∑ r : Fin 4, (∑ l : Fin 4, g l b' * dgInvOfDg gInv dg p l r) *
          (dg q a' r + dg a' q r - dg r q a') +
        (1 / 2 : ℝ) * ∑ r : Fin 4, (∑ l : Fin 4, g b' l * gInv l r) *
          (d2g p q a' r + d2g p a' q r - d2g p r q a') := by
      simp_rw [hex_term, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    have hg1 : (∑ l : Fin 4, dg p l b' * gam l q a') =
        (1 / 2 : ℝ) * ∑ r : Fin 4, (∑ l : Fin 4, dg p l b' * gInv l r) *
          (dg q a' r + dg a' q r - dg r q a') := by
      simp only [gam, koszul4, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [d_mul_gInv_zero hinv hg_sym hdg_sym p b'] at hex
    rw [Finset.sum_add_distrib, hg1, hex,
      sum_kron_left hinv (fun r => d2g p q a' r + d2g p a' q r - d2g p r q a') b']
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
    ring
  have h1 := hhalf a b
  have h2 : (∑ l : Fin 4, (dg p a l * gam l q b + g a l * dgam p l q b)) =
      (1 / 2 : ℝ) * (d2g p q b a + d2g p b q a - d2g p a q b) := by
    convert hhalf b a using 2 with l
    rw [hdg_sym p a l, hg_sym a l]
  have hsum : (∑ l : Fin 4,
      (dg p l b * gam l q a + g l b * dgam p l q a + dg p a l * gam l q b + g a l * dgam p l q b)) =
      (∑ l : Fin 4, (dg p l b * gam l q a + g l b * dgam p l q a)) +
      (∑ l : Fin 4, (dg p a l * gam l q b + g a l * dgam p l q b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsum, h1, h2, hd2g_sym p q b a]
  ring

private lemma riemannDown4_skew_first_two {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hinv : g * gInv = 1)
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a)
    (hd2g_comm : ∀ p q a b : Fin 4, d2g p q a b = d2g q p a b)
    (a b p q : Fin 4) :
    riemannDown4 g (koszul4 gInv dg) (dkoszul4 gInv dg d2g) a b p q +
      riemannDown4 g (koszul4 gInv dg) (dkoszul4 gInv dg d2g) b a p q = 0 := by
  let gam := koszul4 gInv dg
  let dgam := dkoszul4 gInv dg d2g
  have hdiff : d2g q p a b - d2g p q a b = 0 := by rw [hd2g_comm q p a b, sub_self]
  rw [d2g_from_koszul_sym hg_sym hinv hdg_sym hd2g_sym q p a b,
    d2g_from_koszul_sym hg_sym hinv hdg_sym hd2g_sym p q a b] at hdiff
  have hsub_dg1 : (∑ l : Fin 4, (dg q l b * gam l p a - dg p l b * gam l q a)) =
      ∑ s : Fin 4, g s b * ∑ l : Fin 4, (gam s q l * gam l p a - gam s p l * gam l q a) +
      ∑ l : Fin 4, ∑ s : Fin 4, g l s * (gam l p a * gam s q b - gam l q a * gam s p b) := by
    have hex : ∀ l : Fin 4, dg q l b * gam l p a - dg p l b * gam l q a =
        ∑ s : Fin 4, (g s b * (gam s q l * gam l p a - gam s p l * gam l q a) +
          g l s * (gam l p a * gam s q b - gam l q a * gam s p b)) := by
      intro l
      rw [covDeriv_g_zero hg_sym hinv hdg_sym q l b, covDeriv_g_zero hg_sym hinv hdg_sym p l b,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hex, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
  have hsub_dg2 : (∑ l : Fin 4, (dg q a l * gam l p b - dg p a l * gam l q b)) =
      ∑ s : Fin 4, g a s * ∑ l : Fin 4, (gam s q l * gam l p b - gam s p l * gam l q b) +
      ∑ l : Fin 4, ∑ s : Fin 4, g l s * (gam l p b * gam s q a - gam l q b * gam s p a) := by
    have hex : ∀ l : Fin 4, dg q a l * gam l p b - dg p a l * gam l q b =
        ∑ s : Fin 4, (g a s * (gam s q l * gam l p b - gam s p l * gam l q b) +
          g s l * (gam l p b * gam s q a - gam l q b * gam s p a)) := by
      intro l
      rw [covDeriv_g_zero hg_sym hinv hdg_sym q a l, covDeriv_g_zero hg_sym hinv hdg_sym p a l,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hex, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hg_sym s l]
  have hcross : (∑ l : Fin 4, ∑ s : Fin 4, g l s * (gam l p a * gam s q b - gam l q a * gam s p b)) +
      (∑ l : Fin 4, ∑ s : Fin 4, g l s * (gam l p b * gam s q a - gam l q b * gam s p a)) = 0 := by
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hg_sym s l]
    ring
  have hsplit : (∑ l : Fin 4,
        (dg q l b * gam l p a + g l b * dgam q l p a + dg q a l * gam l p b + g a l * dgam q l p b) -
      ∑ l : Fin 4,
        (dg p l b * gam l q a + g l b * dgam p l q a + dg p a l * gam l q b + g a l * dgam p l q b)) =
      (∑ l : Fin 4, (dg q l b * gam l p a - dg p l b * gam l q a)) +
      (∑ l : Fin 4, (dg q a l * gam l p b - dg p a l * gam l q b)) +
      (∑ l : Fin 4, g l b * (dgam q l p a - dgam p l q a)) +
      (∑ l : Fin 4, g a l * (dgam q l p b - dgam p l q b)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsplit, hsub_dg1, hsub_dg2] at hdiff
  have hr1 : riemannDown4 g gam dgam b a p q =
      ∑ l : Fin 4, g b l * (dgam p l q a - dgam q l p a +
        ∑ s : Fin 4, (gam l p s * gam s q a - gam l q s * gam s p a)) := rfl
  have hr2 : riemannDown4 g gam dgam a b p q =
      ∑ l : Fin 4, g a l * (dgam p l q b - dgam q l p b +
        ∑ s : Fin 4, (gam l p s * gam s q b - gam l q s * gam s p b)) := rfl
  have hlhs : riemannDown4 g gam dgam a b p q + riemannDown4 g gam dgam b a p q =
      -((∑ l : Fin 4, g l b * (dgam q l p a - dgam p l q a)) +
        (∑ l : Fin 4, g a l * (dgam q l p b - dgam p l q b)) +
        (∑ s : Fin 4, g s b * ∑ l : Fin 4, (gam s q l * gam l p a - gam s p l * gam l q a)) +
        (∑ s : Fin 4, g a s * ∑ l : Fin 4, (gam s q l * gam l p b - gam s p l * gam l q b))) := by
    rw [hr1, hr2]
    have hb1 : (∑ l : Fin 4, g b l * (dgam p l q a - dgam q l p a +
          ∑ s : Fin 4, (gam l p s * gam s q a - gam l q s * gam s p a))) =
        -(∑ l : Fin 4, g l b * (dgam q l p a - dgam p l q a)) -
          ∑ s : Fin 4, g s b * ∑ l : Fin 4, (gam s q l * gam l p a - gam s p l * gam l q a) := by
      have ha1 : (∑ l : Fin 4, g b l * (dgam p l q a - dgam q l p a)) =
          -(∑ l : Fin 4, g l b * (dgam q l p a - dgam p l q a)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => by rw [hg_sym b l]; ring
      have ha2 : (∑ l : Fin 4, g b l * ∑ s : Fin 4, (gam l p s * gam s q a - gam l q s * gam s p a)) =
          -(∑ s : Fin 4, g s b * ∑ l : Fin 4, (gam s q l * gam l p a - gam s p l * gam l q a)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hg_sym b l, ← mul_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [ha1, ha2]
      ring
    have hb2 : (∑ l : Fin 4, g a l * (dgam p l q b - dgam q l p b +
          ∑ s : Fin 4, (gam l p s * gam s q b - gam l q s * gam s p b))) =
        -(∑ l : Fin 4, g a l * (dgam q l p b - dgam p l q b)) -
          ∑ s : Fin 4, g a s * ∑ l : Fin 4, (gam s q l * gam l p b - gam s p l * gam l q b) := by
      have ha1 : (∑ l : Fin 4, g a l * (dgam p l q b - dgam q l p b)) =
          -(∑ l : Fin 4, g a l * (dgam q l p b - dgam p l q b)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      have ha2 : (∑ l : Fin 4, g a l * ∑ s : Fin 4, (gam l p s * gam s q b - gam l q s * gam s p b)) =
          -(∑ s : Fin 4, g a s * ∑ l : Fin 4, (gam s q l * gam l p b - gam s p l * gam l q b)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_neg]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [ha1, ha2]
      ring
    rw [hb1, hb2]
    ring
  rw [hlhs]
  linarith

private lemma riemann4_cyclic {gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hgsym : ∀ l a b : Fin 4, gamma l a b = gamma l b a)
    (hdgsym : ∀ p l a b : Fin 4, dgamma p l a b = dgamma p l b a)
    (rho sig mu nu : Fin 4) :
    riemann4 gamma dgamma rho sig mu nu + riemann4 gamma dgamma rho mu nu sig +
      riemann4 gamma dgamma rho nu sig mu = 0 := by
  unfold riemann4
  have h1 : dgamma mu rho nu sig - dgamma nu rho mu sig +
      (dgamma nu rho sig mu - dgamma sig rho nu mu) +
      (dgamma sig rho mu nu - dgamma mu rho sig nu) = 0 := by
    rw [hdgsym mu rho nu sig, hdgsym nu rho mu sig, hdgsym sig rho nu mu]
    ring
  have h2 : (∑ lam : Fin 4, (gamma rho mu lam * gamma lam nu sig - gamma rho nu lam * gamma lam mu sig)) +
      (∑ lam : Fin 4, (gamma rho nu lam * gamma lam sig mu - gamma rho sig lam * gamma lam nu mu)) +
      (∑ lam : Fin 4, (gamma rho sig lam * gamma lam mu nu - gamma rho mu lam * gamma lam sig nu)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [hgsym lam nu sig, hgsym lam mu sig, hgsym lam mu nu]
    ring
  linarith

private lemma riemannDown4_cyclic {g : Matrix (Fin 4) (Fin 4) ℝ}
    {gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hgsym : ∀ l a b : Fin 4, gamma l a b = gamma l b a)
    (hdgsym : ∀ p l a b : Fin 4, dgamma p l a b = dgamma p l b a)
    (a b c d : Fin 4) :
    riemannDown4 g gamma dgamma a b c d + riemannDown4 g gamma dgamma a c d b +
      riemannDown4 g gamma dgamma a d b c = 0 := by
  unfold riemannDown4
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun rho _ => ?_
  have hc := riemann4_cyclic hgsym hdgsym rho b c d
  calc g a rho * riemann4 gamma dgamma rho b c d +
        g a rho * riemann4 gamma dgamma rho c d b +
        g a rho * riemann4 gamma dgamma rho d b c
      = g a rho * (riemann4 gamma dgamma rho b c d + riemann4 gamma dgamma rho c d b +
          riemann4 gamma dgamma rho d b c) := by ring
    _ = 0 := by rw [hc, mul_zero]

private lemma riemannDown4_pair_sym {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hinv : g * gInv = 1)
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a)
    (hd2g_comm : ∀ p q a b : Fin 4, d2g p q a b = d2g q p a b) (a b c d : Fin 4) :
    riemannDown4 g (koszul4 gInv dg) (dkoszul4 gInv dg d2g) a b c d =
      riemannDown4 g (koszul4 gInv dg) (dkoszul4 gInv dg d2g) c d a b := by
  let gam := koszul4 gInv dg
  let dgam := dkoszul4 gInv dg d2g
  let R := riemannDown4 g gam dgam
  have hs34 : ∀ p q r s, R p q s r = -R p q r s := fun p q r s => riemannDown4_antisym g gam dgam p q r s
  have hs12 : ∀ p q r s, R q p r s = -R p q r s := fun p q r s => by
    have h := riemannDown4_skew_first_two hg_sym hinv hdg_sym hd2g_sym hd2g_comm p q r s
    linarith
  have hcyc : ∀ p q r s, R p q r s + R p r s q + R p s q r = 0 := fun p q r s =>
    riemannDown4_cyclic (koszul_sym_23 gInv hdg_sym) (dkoszul4_sym_34 gInv hdg_sym hd2g_sym) p q r s
  have e1 := hcyc a b c d
  have e2 := hcyc b c d a
  have e3 := hcyc c d a b
  have e4 := hcyc d a b c
  have h12 : R a c d b = -R c a d b := by linarith [hs12 a c d b]
  have h13 : R a d b c = -R d a b c := by linarith [hs12 a d b c]
  have h21 : R b c d a = -R c b d a := by linarith [hs12 b c d a]
  have h22 : R b d a c = -R b d c a := hs34 b d c a
  have h23 : R b a c d = -R a b c d := hs12 a b c d
  have h32 : R c a b d = -R a c b d := hs12 a c b d
  have h33 : R c b d a = -R c b a d := hs34 c b a d
  have h42 : R d b c a = -R b d c a := hs12 b d c a
  have h43 : R d c a b = -R c d a b := hs12 c d a b
  have h_ac : R a c b d = -R a c d b := hs34 a c d b
  have h_ca_ad : R c a d b = -R c a b d := hs34 c a b d
  have h_cb_ad : R c b a d = -R b c a d := hs12 b c a d
  linarith

private lemma dRiemann4_skew_34 {gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (p rho sig mu nu : Fin 4) :
    dRiemann4 gamma dgamma d2gamma p rho sig nu mu =
      -dRiemann4 gamma dgamma d2gamma p rho sig mu nu := by
  unfold dRiemann4
  have hs : (∑ lam : Fin 4,
      (dgamma p rho nu lam * gamma lam mu sig + gamma rho nu lam * dgamma p lam mu sig -
        dgamma p rho mu lam * gamma lam nu sig - gamma rho mu lam * dgamma p lam nu sig)) +
      (∑ lam : Fin 4,
        (dgamma p rho mu lam * gamma lam nu sig + gamma rho mu lam * dgamma p lam nu sig -
          dgamma p rho nu lam * gamma lam mu sig - gamma rho nu lam * dgamma p lam mu sig)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun lam _ => by ring
  linear_combination hs

private lemma covDerivRiem4_skew_34 {gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (p rho sig mu nu : Fin 4) :
    covDerivRiem4 gamma dgamma d2gamma p rho sig nu mu =
      -covDerivRiem4 gamma dgamma d2gamma p rho sig mu nu := by
  unfold covDerivRiem4
  rw [dRiemann4_skew_34]
  have h0a : (∑ lam : Fin 4, gamma rho p lam * riemann4 gamma dgamma lam sig nu mu) =
      -∑ lam : Fin 4, gamma rho p lam * riemann4 gamma dgamma lam sig mu nu := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [riemann4_antisym gamma dgamma lam sig mu nu]
    ring
  have h0b : (∑ lam : Fin 4, gamma lam p sig * riemann4 gamma dgamma rho lam nu mu) =
      -∑ lam : Fin 4, gamma lam p sig * riemann4 gamma dgamma rho lam mu nu := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [riemann4_antisym gamma dgamma rho lam mu nu]
    ring
  have h1 : (∑ lam : Fin 4, gamma lam p nu * riemann4 gamma dgamma rho sig lam mu) =
      -∑ lam : Fin 4, gamma lam p nu * riemann4 gamma dgamma rho sig mu lam := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [riemann4_antisym gamma dgamma rho sig mu lam]
    ring
  have h2 : (∑ lam : Fin 4, gamma lam p mu * riemann4 gamma dgamma rho sig nu lam) =
      -∑ lam : Fin 4, gamma lam p mu * riemann4 gamma dgamma rho sig lam nu := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [riemann4_antisym gamma dgamma rho sig nu lam]
    ring
  rw [h0a, h0b, h1, h2]
  ring

private lemma bianchi2_cyclic_up {gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hgsym : ∀ l a b : Fin 4, gamma l a b = gamma l b a)
    (_hdgsym : ∀ p l a b : Fin 4, dgamma p l a b = dgamma p l b a)
    (hd2g_comm : ∀ p q l a b : Fin 4, d2gamma p q l a b = d2gamma q p l a b)
    (p rho sig mu nu : Fin 4) :
    covDerivRiem4 gamma dgamma d2gamma p rho sig mu nu +
      covDerivRiem4 gamma dgamma d2gamma mu rho sig nu p +
      covDerivRiem4 gamma dgamma d2gamma nu rho sig p mu = 0 := by
  unfold covDerivRiem4 dRiemann4 riemann4
  have hd2 : (d2gamma p mu rho nu sig - d2gamma p nu rho mu sig) +
      (d2gamma mu nu rho p sig - d2gamma mu p rho nu sig) +
      (d2gamma nu p rho mu sig - d2gamma nu mu rho p sig) = 0 := by
    rw [hd2g_comm p mu rho nu sig, hd2g_comm p nu rho mu sig, hd2g_comm mu nu rho p sig]
    ring
  have h_dg :
      (∑ lam : Fin 4,
        ((dgamma p rho mu lam * gamma lam nu sig + gamma rho mu lam * dgamma p lam nu sig -
          dgamma p rho nu lam * gamma lam mu sig - gamma rho nu lam * dgamma p lam mu sig) +
         (gamma rho p lam * (dgamma mu lam nu sig - dgamma nu lam mu sig) -
          gamma lam p sig * (dgamma mu rho nu lam - dgamma nu rho mu lam) -
          gamma lam p mu * (dgamma lam rho nu sig - dgamma nu rho lam sig) -
          gamma lam p nu * (dgamma mu rho lam sig - dgamma lam rho mu sig)))) +
      (∑ lam : Fin 4,
        ((dgamma mu rho nu lam * gamma lam p sig + gamma rho nu lam * dgamma mu lam p sig -
          dgamma mu rho p lam * gamma lam nu sig - gamma rho p lam * dgamma mu lam nu sig) +
         (gamma rho mu lam * (dgamma nu lam p sig - dgamma p lam nu sig) -
          gamma lam mu sig * (dgamma nu rho p lam - dgamma p rho nu lam) -
          gamma lam mu nu * (dgamma lam rho p sig - dgamma p rho lam sig) -
          gamma lam mu p * (dgamma nu rho lam sig - dgamma lam rho nu sig)))) +
      (∑ lam : Fin 4,
        ((dgamma nu rho p lam * gamma lam mu sig + gamma rho p lam * dgamma nu lam mu sig -
          dgamma nu rho mu lam * gamma lam p sig - gamma rho mu lam * dgamma nu lam p sig) +
         (gamma rho nu lam * (dgamma p lam mu sig - dgamma mu lam p sig) -
          gamma lam nu sig * (dgamma p rho mu lam - dgamma mu rho p lam) -
          gamma lam nu p * (dgamma lam rho mu sig - dgamma mu rho lam sig) -
          gamma lam nu mu * (dgamma p rho lam sig - dgamma lam rho p sig)))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [hgsym lam p mu, hgsym lam p nu, hgsym lam p sig,
      hgsym lam mu sig, hgsym lam mu nu, hgsym lam mu p,
      hgsym lam nu sig, hgsym lam nu p]
    ring
  have h_ggg :
      (∑ lam : Fin 4,
        (gamma rho p lam * (∑ k : Fin 4, (gamma lam mu k * gamma k nu sig - gamma lam nu k * gamma k mu sig)) -
          gamma lam p sig * (∑ k : Fin 4, (gamma rho mu k * gamma k nu lam - gamma rho nu k * gamma k mu lam)) -
          gamma lam p mu * (∑ k : Fin 4, (gamma rho lam k * gamma k nu sig - gamma rho nu k * gamma k lam sig)) -
          gamma lam p nu * (∑ k : Fin 4, (gamma rho mu k * gamma k lam sig - gamma rho lam k * gamma k mu sig)))) +
      (∑ lam : Fin 4,
        (gamma rho mu lam * (∑ k : Fin 4, (gamma lam nu k * gamma k p sig - gamma lam p k * gamma k nu sig)) -
          gamma lam mu sig * (∑ k : Fin 4, (gamma rho nu k * gamma k p lam - gamma rho p k * gamma k nu lam)) -
          gamma lam mu nu * (∑ k : Fin 4, (gamma rho lam k * gamma k p sig - gamma rho p k * gamma k lam sig)) -
          gamma lam mu p * (∑ k : Fin 4, (gamma rho nu k * gamma k lam sig - gamma rho lam k * gamma k nu sig)))) +
      (∑ lam : Fin 4,
        (gamma rho nu lam * (∑ k : Fin 4, (gamma lam p k * gamma k mu sig - gamma lam mu k * gamma k p sig)) -
          gamma lam nu sig * (∑ k : Fin 4, (gamma rho p k * gamma k mu lam - gamma rho mu k * gamma k p lam)) -
          gamma lam nu p * (∑ k : Fin 4, (gamma rho lam k * gamma k mu sig - gamma rho mu k * gamma k lam sig)) -
          gamma lam nu mu * (∑ k : Fin 4, (gamma rho p k * gamma k lam sig - gamma rho lam k * gamma k p sig)))) = 0 := by
    let A : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c =>
      ∑ lam : Fin 4, ∑ k : Fin 4, gamma rho a lam * (gamma lam b k * gamma k c sig - gamma lam c k * gamma k b sig)
    let B : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c =>
      ∑ lam : Fin 4, ∑ k : Fin 4, gamma lam a sig * (gamma rho b k * gamma k c lam - gamma rho c k * gamma k b lam)
    let C : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c =>
      ∑ lam : Fin 4, ∑ k : Fin 4, (gamma lam a b * (gamma rho lam k * gamma k c sig - gamma rho c k * gamma k lam sig) +
        gamma lam a c * (gamma rho b k * gamma k lam sig - gamma rho lam k * gamma k b sig))
    have hAB_cyc : A p mu nu + A mu nu p + A nu p mu - (B p mu nu + B mu nu p + B nu p mu) = 0 := by
      have hB_swap : ∀ a b c : Fin 4, B a b c =
          ∑ lam : Fin 4, ∑ k : Fin 4, gamma k a sig * (gamma rho b lam * gamma lam c k - gamma rho c lam * gamma lam b k) := by
        intro a b c; dsimp [B]; exact Finset.sum_comm
      rw [hB_swap p mu nu, hB_swap mu nu p, hB_swap nu p mu]
      simp only [A, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun k _ => ?_
      ring
    have hC_cyc : C p mu nu + C mu nu p + C nu p mu = 0 := by
      simp only [C, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun k _ => ?_
      rw [hgsym lam p mu, hgsym lam p nu, hgsym lam mu nu]
      ring
    have hfull : ∀ a b c : Fin 4,
        (∑ lam : Fin 4,
          (gamma rho a lam * (∑ k : Fin 4, (gamma lam b k * gamma k c sig - gamma lam c k * gamma k b sig)) -
            gamma lam a sig * (∑ k : Fin 4, (gamma rho b k * gamma k c lam - gamma rho c k * gamma k b lam)) -
            gamma lam a b * (∑ k : Fin 4, (gamma rho lam k * gamma k c sig - gamma rho c k * gamma k lam sig)) -
            gamma lam a c * (∑ k : Fin 4, (gamma rho b k * gamma k lam sig - gamma rho lam k * gamma k b sig)))) =
        A a b c - B a b c - C a b c := by
      intro a b c
      simp only [A, B, C, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hfull p mu nu, hfull mu nu p, hfull nu p mu]
    linarith
  have hsplit_term : ∀ a b c : Fin 4,
      d2gamma a b rho c sig - d2gamma a c rho b sig +
        ∑ lam : Fin 4,
          (dgamma a rho b lam * gamma lam c sig + gamma rho b lam * dgamma a lam c sig -
            dgamma a rho c lam * gamma lam b sig - gamma rho c lam * dgamma a lam b sig) +
        ∑ lam : Fin 4,
          gamma rho a lam * (dgamma b lam c sig - dgamma c lam b sig +
            ∑ k : Fin 4, (gamma lam b k * gamma k c sig - gamma lam c k * gamma k b sig)) -
        ∑ lam : Fin 4,
          gamma lam a sig * (dgamma b rho c lam - dgamma c rho b lam +
            ∑ k : Fin 4, (gamma rho b k * gamma k c lam - gamma rho c k * gamma k b lam)) -
        ∑ lam : Fin 4,
          gamma lam a b * (dgamma lam rho c sig - dgamma c rho lam sig +
            ∑ k : Fin 4, (gamma rho lam k * gamma k c sig - gamma rho c k * gamma k lam sig)) -
        ∑ lam : Fin 4,
          gamma lam a c * (dgamma b rho lam sig - dgamma lam rho b sig +
            ∑ k : Fin 4, (gamma rho b k * gamma k lam sig - gamma rho lam k * gamma k b sig)) =
      (d2gamma a b rho c sig - d2gamma a c rho b sig) +
      (∑ lam : Fin 4,
        ((dgamma a rho b lam * gamma lam c sig + gamma rho b lam * dgamma a lam c sig -
          dgamma a rho c lam * gamma lam b sig - gamma rho c lam * dgamma a lam b sig) +
         (gamma rho a lam * (dgamma b lam c sig - dgamma c lam b sig) -
          gamma lam a sig * (dgamma b rho c lam - dgamma c rho b lam) -
          gamma lam a b * (dgamma lam rho c sig - dgamma c rho lam sig) -
          gamma lam a c * (dgamma b rho lam sig - dgamma lam rho b sig)))) +
      (∑ lam : Fin 4,
        (gamma rho a lam * (∑ k : Fin 4, (gamma lam b k * gamma k c sig - gamma lam c k * gamma k b sig)) -
          gamma lam a sig * (∑ k : Fin 4, (gamma rho b k * gamma k c lam - gamma rho c k * gamma k b lam)) -
          gamma lam a b * (∑ k : Fin 4, (gamma rho lam k * gamma k c sig - gamma rho c k * gamma k lam sig)) -
          gamma lam a c * (∑ k : Fin 4, (gamma rho b k * gamma k lam sig - gamma rho lam k * gamma k b sig)))) := by
    intro a b c
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsplit_term p mu nu, hsplit_term mu nu p, hsplit_term nu p mu]
  linarith

private lemma g_mul_d2gInv_zero {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} (hinv : g * gInv = 1) (p q : Fin 4) :
    g * d2gInvOfD2g gInv dg d2g p q =
      -(dg q * dgInvOfDg gInv dg p + d2g p q * gInv + dg p * dgInvOfDg gInv dg q) := by
  have h1 : g * dgInvOfDg gInv dg q = -(dg q * gInv) := by
    unfold dgInvOfDg
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  unfold d2gInvOfD2g
  rw [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_add]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  ext a b
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, neg_mul]
  have h3 : (-∑ j : Fin 4, (∑ j_1 : Fin 4, (∑ j_2 : Fin 4, dg q a j_2 * gInv j_2 j_1) * dg p j_1 j) * gInv j b) =
      ∑ x : Fin 4, dg q a x * dgInvOfDg gInv dg p x b := by
    simp only [dgInvOfDg, Matrix.neg_apply, Matrix.mul_apply, mul_neg,
      Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    apply congrArg Neg.neg
    have hcomm1 : ∀ j : Fin 4,
        (∑ j_1 : Fin 4, ∑ j_2 : Fin 4, dg q a j_2 * gInv j_2 j_1 * dg p j_1 j * gInv j b) =
        ∑ j_2 : Fin 4, ∑ j_1 : Fin 4, dg q a j_2 * gInv j_2 j_1 * dg p j_1 j * gInv j b :=
      fun _ => Finset.sum_comm
    simp_rw [hcomm1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j_2 _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun j_1 _ => by ring
  rw [h3]

private lemma d3g_from_koszul_sym {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d3g : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hinv : g * gInv = 1)
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a)
    (hd3g_sym : ∀ r p q a b : Fin 4, d3g r p q a b = d3g r p q b a)
    (r p q a b : Fin 4) :
    d3g r p q a b = ∑ l : Fin 4,
      (d2g r p l b * koszul4 gInv dg l q a + dg p l b * dkoszul4 gInv dg d2g r l q a +
       dg r l b * dkoszul4 gInv dg d2g p l q a + g l b * d2koszul4 gInv dg d2g d3g r p l q a +
       d2g r p a l * koszul4 gInv dg l q b + dg p a l * dkoszul4 gInv dg d2g r l q b +
       dg r a l * dkoszul4 gInv dg d2g p l q b + g a l * d2koszul4 gInv dg d2g d3g r p l q b) := by
  let gam := koszul4 gInv dg
  let dgam := dkoszul4 gInv dg d2g
  let d2gam := d2koszul4 gInv dg d2g d3g
  let dgI := dgInvOfDg gInv dg
  let d2gI := d2gInvOfD2g gInv dg d2g
  have hk_r : ∀ a' k s : Fin 4, (∑ l : Fin 4, g l k * dgI a' l s) =
      -(∑ l : Fin 4, dg a' l k * gInv l s) := fun a' k s =>
    d_mul_gInv_zero hinv hg_sym hdg_sym a' k s
  have hk_2 : ∀ k s : Fin 4, (∑ l : Fin 4, g l k * d2gI r p l s) =
      -(∑ l : Fin 4, (dg p k l * dgI r l s + d2g r p k l * gInv l s + dg r k l * dgI p l s)) := by
    intro k s
    have hmat := congrFun (congrFun (@g_mul_d2gInv_zero g gInv dg d2g hinv r p) k) s
    have hs : (∑ l : Fin 4, g k l * d2gI r p l s) = ∑ l : Fin 4, g l k * d2gI r p l s := by
      refine Finset.sum_congr rfl fun l _ => by rw [hg_sym k l]
    rw [← hs]
    simpa only [Matrix.mul_apply, Matrix.neg_apply, Matrix.add_apply, Finset.sum_add_distrib] using hmat
  have hhalf : ∀ a' b' : Fin 4,
      (∑ l : Fin 4, (d2g r p l b' * gam l q a' + dg p l b' * dgam r l q a' +
        dg r l b' * dgam p l q a' + g l b' * d2gam r p l q a')) =
      (1 / 2 : ℝ) * (d3g r p q a' b' + d3g r p a' q b' - d3g r p b' q a') := by
    intro a' b'
    let T := fun s => dg q a' s + dg a' q s - dg s q a'
    let dTp := fun s => d2g p q a' s + d2g p a' q s - d2g p s q a'
    let dTr := fun s => d2g r q a' s + d2g r a' q s - d2g r s q a'
    let d2T := fun s => d3g r p q a' s + d3g r p a' q s - d3g r p s q a'
    have hd2gam_sum : (∑ l : Fin 4, g l b' * d2gam r p l q a') =
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, g l b' * d2gI r p l s) * T s +
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, g l b' * dgI p l s) * dTr s +
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, g l b' * dgI r l s) * dTp s +
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, g b' l * gInv l s) * d2T s := by
      have hterm : ∀ l : Fin 4, g l b' * d2gam r p l q a' =
          (∑ s : Fin 4, (1 / 2 : ℝ) * (g l b' * d2gI r p l s) * T s) +
          (∑ s : Fin 4, (1 / 2 : ℝ) * (g l b' * dgI p l s) * dTr s) +
          (∑ s : Fin 4, (1 / 2 : ℝ) * (g l b' * dgI r l s) * dTp s) +
          (∑ s : Fin 4, (1 / 2 : ℝ) * (g b' l * gInv l s) * d2T s) := by
        intro l
        simp only [d2gam, d2koszul4, T, dTp, dTr, d2T, dgI, d2gI, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hg_sym l b']; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      all_goals
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    have hdgam_p : (∑ l : Fin 4, dg p l b' * dgam r l q a') =
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg p b' l * dgI r l s) * T s +
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg p l b' * gInv l s) * dTr s := by
      have hterm : ∀ l : Fin 4, dg p l b' * dgam r l q a' =
          (∑ s : Fin 4, (1 / 2 : ℝ) * (dg p b' l * dgI r l s) * T s) +
          (∑ s : Fin 4, (1 / 2 : ℝ) * (dg p l b' * gInv l s) * dTr s) := by
        intro l
        simp only [dgam, dkoszul4, T, dTr, dgI, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hdg_sym p l b']; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      all_goals
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    have hdgam_r : (∑ l : Fin 4, dg r l b' * dgam p l q a') =
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg r b' l * dgI p l s) * T s +
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg r l b' * gInv l s) * dTp s := by
      have hterm : ∀ l : Fin 4, dg r l b' * dgam p l q a' =
          (∑ s : Fin 4, (1 / 2 : ℝ) * (dg r b' l * dgI p l s) * T s) +
          (∑ s : Fin 4, (1 / 2 : ℝ) * (dg r l b' * gInv l s) * dTp s) := by
        intro l
        simp only [dgam, dkoszul4, T, dTp, dgI, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hdg_sym r l b']; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      all_goals
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    have hgam_rp : (∑ l : Fin 4, d2g r p l b' * gam l q a') =
        (1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, d2g r p b' l * gInv l s) * T s := by
      simp only [gam, koszul4, T, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [hd2g_sym r p l b']; ring
    simp_rw [hk_2 b', hk_r r b', hk_r p b'] at hd2gam_sum
    have hsplit_s : (1 / 2 : ℝ) * ∑ s : Fin 4, (-(∑ l : Fin 4,
          (dg p b' l * dgI r l s + d2g r p b' l * gInv l s + dg r b' l * dgI p l s))) * T s =
        -((1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg p b' l * dgI r l s) * T s) -
        ((1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, d2g r p b' l * gInv l s) * T s) -
        ((1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg r b' l * dgI p l s) * T s) := by
      have hs_el : ∀ s : Fin 4, (-(∑ l : Fin 4,
            (dg p b' l * dgI r l s + d2g r p b' l * gInv l s + dg r b' l * dgI p l s))) * T s =
          -((∑ l : Fin 4, dg p b' l * dgI r l s) * T s) -
            (∑ l : Fin 4, d2g r p b' l * gInv l s) * T s -
            (∑ l : Fin 4, dg r b' l * dgI p l s) * T s := by
        intro s
        simp only [Finset.sum_add_distrib]
        ring
      simp_rw [hs_el, Finset.sum_sub_distrib]
      simp only [Finset.sum_neg_distrib]
      ring
    have hd2gam_sum' : (∑ l : Fin 4, g l b' * d2gam r p l q a') =
        -((1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg p b' l * dgI r l s) * T s) -
        ((1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, d2g r p b' l * gInv l s) * T s) -
        ((1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg r b' l * dgI p l s) * T s) -
        ((1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg p l b' * gInv l s) * dTr s) -
        ((1 / 2 : ℝ) * ∑ s : Fin 4, (∑ l : Fin 4, dg r l b' * gInv l s) * dTp s) +
        (1 / 2 : ℝ) * d2T b' := by
      have hk4 := sum_kron_left hinv d2T b'
      have hsym2 : (∑ s : Fin 4, (-(∑ l : Fin 4, dg p l b' * gInv l s)) * dTr s) =
          -∑ s : Fin 4, (∑ l : Fin 4, dg p l b' * gInv l s) * dTr s := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [neg_mul]
      have hsym3 : (∑ s : Fin 4, (-(∑ l : Fin 4, dg r l b' * gInv l s)) * dTp s) =
          -∑ s : Fin 4, (∑ l : Fin 4, dg r l b' * gInv l s) * dTp s := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [neg_mul]
      rw [hk4, hsplit_s, hsym2, hsym3] at hd2gam_sum
      linarith
    have hsum_all : (∑ l : Fin 4, (d2g r p l b' * gam l q a' + dg p l b' * dgam r l q a' +
          dg r l b' * dgam p l q a' + g l b' * d2gam r p l q a')) =
        (∑ l : Fin 4, d2g r p l b' * gam l q a') +
        (∑ l : Fin 4, dg p l b' * dgam r l q a') +
        (∑ l : Fin 4, dg r l b' * dgam p l q a') +
        (∑ l : Fin 4, g l b' * d2gam r p l q a') := by
      simp only [← Finset.sum_add_distrib]
    rw [hsum_all, hgam_rp, hdgam_p, hdgam_r, hd2gam_sum']
    dsimp [d2T]
    ring
  have h1 := hhalf a b
  have h2 : (∑ l : Fin 4, (d2g r p a l * gam l q b + dg p a l * dgam r l q b +
        dg r a l * dgam p l q b + g a l * d2gam r p l q b)) =
      (1 / 2 : ℝ) * (d3g r p q b a + d3g r p b q a - d3g r p a q b) := by
    convert hhalf b a using 2 with l
    rw [hd2g_sym r p a l, hdg_sym p a l, hdg_sym r a l, hg_sym a l]
  have hsum : (∑ l : Fin 4,
      (d2g r p l b * gam l q a + dg p l b * dgam r l q a +
       dg r l b * dgam p l q a + g l b * d2gam r p l q a +
       d2g r p a l * gam l q b + dg p a l * dgam r l q b +
       dg r a l * dgam p l q b + g a l * d2gam r p l q b)) =
      (∑ l : Fin 4, (d2g r p l b * gam l q a + dg p l b * dgam r l q a +
        dg r l b * dgam p l q a + g l b * d2gam r p l q a)) +
      (∑ l : Fin 4, (d2g r p a l * gam l q b + dg p a l * dgam r l q b +
        dg r a l * dgam p l q b + g a l * d2gam r p l q b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsum, h1, h2, hd3g_sym r p q b a]
  ring

private noncomputable def covDerivRiem4Down (g : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2gamma : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (p a b mu nu : Fin 4) : ℝ :=
  ∑ rho : Fin 4, g a rho * covDerivRiem4 gamma dgamma d2gamma p rho b mu nu

private lemma covDerivRiem4_down_skew_first_two {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d3g : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hinv : g * gInv = 1)
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a)
    (hd2g_comm : ∀ p q a b : Fin 4, d2g p q a b = d2g q p a b)
    (hd3g_sym : ∀ r p q a b : Fin 4, d3g r p q a b = d3g r p q b a)
    (hd3g_comm23 : ∀ r p q a b : Fin 4, d3g r p q a b = d3g r q p a b)
    (r a b p q : Fin 4) :
    covDerivRiem4Down g (koszul4 gInv dg) (dkoszul4 gInv dg d2g) (d2koszul4 gInv dg d2g d3g) r a b p q +
      covDerivRiem4Down g (koszul4 gInv dg) (dkoszul4 gInv dg d2g) (d2koszul4 gInv dg d2g d3g) r b a p q = 0 := by
  let gam := koszul4 gInv dg
  let dgam := dkoszul4 gInv dg d2g
  let d2gam := d2koszul4 gInv dg d2g d3g
  have hd_skew : (∑ rho : Fin 4, (dg r a rho * riemann4 gam dgam rho b p q +
        g a rho * dRiemann4 gam dgam d2gam r rho b p q)) +
      (∑ rho : Fin 4, (dg r b rho * riemann4 gam dgam rho a p q +
        g b rho * dRiemann4 gam dgam d2gam r rho a p q)) = 0 := by
    have hdiff : d3g r q p a b - d3g r p q a b = 0 := by rw [hd3g_comm23 r q p a b, sub_self]
    rw [d3g_from_koszul_sym hg_sym hinv hdg_sym hd2g_sym hd3g_sym r q p a b,
      d3g_from_koszul_sym hg_sym hinv hdg_sym hd2g_sym hd3g_sym r p q a b] at hdiff
    change (∑ l : Fin 4,
          (d2g r q l b * gam l p a + dg q l b * dgam r l p a +
           dg r l b * dgam q l p a + g l b * d2gam r q l p a +
           d2g r q a l * gam l p b + dg q a l * dgam r l p b +
           dg r a l * dgam q l p b + g a l * d2gam r q l p b)) -
        (∑ l : Fin 4,
          (d2g r p l b * gam l q a + dg p l b * dgam r l q a +
           dg r l b * dgam p l q a + g l b * d2gam r p l q a +
           d2g r p a l * gam l q b + dg p a l * dgam r l q b +
           dg r a l * dgam p l q b + g a l * d2gam r p l q b)) = 0 at hdiff
    -- Substitute covDeriv_g_zero for dg and d2g_from_koszul_sym for d2g:
    have hc_g : ∀ u v w : Fin 4, dg u v w = ∑ s : Fin 4, (g s w * gam s u v + g v s * gam s u w) :=
      fun u v w => covDeriv_g_zero hg_sym hinv hdg_sym u v w
    have hc_2g : ∀ u v a' b' : Fin 4, d2g u v a' b' =
        ∑ s : Fin 4, (dg u s b' * gam s v a' + g s b' * dgam u s v a' +
          dg u a' s * gam s v b' + g a' s * dgam u s v b') :=
      fun u v a' b' => d2g_from_koszul_sym hg_sym hinv hdg_sym hd2g_sym u v a' b'
    -- Notice: the algebraic identity between `d3g r q p a b - d3g r p q a b` and `d_r (R_{a b p q} + R_{b a p q})`
    -- is symmetric under applying `hc_g` and `hc_2g`! Expand both sides into sums over `(rho, l)`!
    have hexpand_R : ∀ a' b' : Fin 4,
        (∑ rho : Fin 4, (dg r a' rho * riemann4 gam dgam rho b' p q +
          g a' rho * dRiemann4 gam dgam d2gam r rho b' p q)) =
        ∑ rho : Fin 4, (dg r a' rho * (dgam p rho q b' - dgam q rho p b') +
          g a' rho * (d2gam r p rho q b' - d2gam r q rho p b')) +
        ∑ rho : Fin 4, ∑ l : Fin 4,
          (dg r a' rho * (gam rho p l * gam l q b' - gam rho q l * gam l p b') +
           g a' rho * (dgam r rho p l * gam l q b' + gam rho p l * dgam r l q b' -
             dgam r rho q l * gam l p b' - gam rho q l * dgam r l p b')) := by
      intro a' b'
      simp only [riemann4, dRiemann4, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      ring
    -- Use `riemannDown4_skew_first_two` twice (or directly notice we already have the exact term matching `hdiff`!)
    rw [hexpand_R a b, hexpand_R b a]
    have hsplit : ∀ l : Fin 4,
        (d2g r q l b * gam l p a + dg q l b * dgam r l p a + dg r l b * dgam q l p a + g l b * d2gam r q l p a +
          d2g r q a l * gam l p b + dg q a l * dgam r l p b + dg r a l * dgam q l p b + g a l * d2gam r q l p b) -
        (d2g r p l b * gam l q a + dg p l b * dgam r l q a + dg r l b * dgam p l q a + g l b * d2gam r p l q a +
          d2g r p a l * gam l q b + dg p a l * dgam r l q b + dg r a l * dgam p l q b + g a l * d2gam r p l q b) =
        ((d2g r q l b * gam l p a - d2g r p l b * gam l q a) +
         (d2g r q a l * gam l p b - d2g r p a l * gam l q b) +
         (dg q l b * dgam r l p a - dg p l b * dgam r l q a) +
         (dg q a l * dgam r l p b - dg p a l * dgam r l q b) +
         (dg r l b * (dgam q l p a - dgam p l q a) + dg r a l * (dgam q l p b - dgam p l q b)) +
         (g l b * (d2gam r q l p a - d2gam r p l q a) + g a l * (d2gam r q l p b - d2gam r p l q b))) := by
      intro l; ring
    simp_rw [← Finset.sum_sub_distrib, hsplit, Finset.sum_add_distrib] at hdiff
    have hsplit2 : ∀ A B : Fin 4 → Fin 4 → ℝ,
        (∑ l : Fin 4, ∑ s : Fin 4, (A l s + B l s)) =
        (∑ l : Fin 4, ∑ s : Fin 4, A l s) + (∑ l : Fin 4, ∑ s : Fin 4, B l s) := by
      intro A B
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_add_distrib
    have hs1 : (∑ l : Fin 4, (d2g r q l b * gam l p a - d2g r p l b * gam l q a)) =
        ∑ s : Fin 4, (dg r s b * ∑ l : Fin 4, (gam s q l * gam l p a - gam s p l * gam l q a) +
          g s b * ∑ l : Fin 4, (dgam r s q l * gam l p a - dgam r s p l * gam l q a)) +
        ∑ l : Fin 4, ∑ s : Fin 4, (dg r l s * (gam l p a * gam s q b - gam l q a * gam s p b) +
          g l s * (gam l p a * dgam r s q b - gam l q a * dgam r s p b)) := by
      have hx : ∀ l : Fin 4, d2g r q l b * gam l p a - d2g r p l b * gam l q a =
          ∑ s : Fin 4, ((dg r s b * (gam s q l * gam l p a - gam s p l * gam l q a) +
            g s b * (dgam r s q l * gam l p a - dgam r s p l * gam l q a)) +
            (dg r l s * (gam l p a * gam s q b - gam l q a * gam s p b) +
            g l s * (gam l p a * dgam r s q b - gam l q a * dgam r s p b))) := by
        intro l
        rw [hc_2g r q l b, hc_2g r p l b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hx]
      rw [hsplit2]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hs2 : (∑ l : Fin 4, (d2g r q a l * gam l p b - d2g r p a l * gam l q b)) =
        ∑ s : Fin 4, (dg r a s * ∑ l : Fin 4, (gam s q l * gam l p b - gam s p l * gam l q b) +
          g a s * ∑ l : Fin 4, (dgam r s q l * gam l p b - dgam r s p l * gam l q b)) +
        ∑ l : Fin 4, ∑ s : Fin 4, (dg r s l * (gam l p b * gam s q a - gam l q b * gam s p a) +
          g s l * (gam l p b * dgam r s q a - gam l q b * dgam r s p a)) := by
      have hx : ∀ l : Fin 4, d2g r q a l * gam l p b - d2g r p a l * gam l q b =
          ∑ s : Fin 4, ((dg r a s * (gam s q l * gam l p b - gam s p l * gam l q b) +
            g a s * (dgam r s q l * gam l p b - dgam r s p l * gam l q b)) +
            (dg r s l * (gam l p b * gam s q a - gam l q b * gam s p a) +
            g s l * (gam l p b * dgam r s q a - gam l q b * dgam r s p a))) := by
        intro l
        rw [hc_2g r q a l, hc_2g r p a l, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hx]
      rw [hsplit2]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hs3 : (∑ l : Fin 4, (dg q l b * dgam r l p a - dg p l b * dgam r l q a)) =
        ∑ s : Fin 4, g s b * ∑ l : Fin 4, (gam s q l * dgam r l p a - gam s p l * dgam r l q a) +
        ∑ l : Fin 4, ∑ s : Fin 4, g l s * (dgam r l p a * gam s q b - dgam r l q a * gam s p b) := by
      have hx : ∀ l : Fin 4, dg q l b * dgam r l p a - dg p l b * dgam r l q a =
          ∑ s : Fin 4, (g s b * (gam s q l * dgam r l p a - gam s p l * dgam r l q a) +
            g l s * (dgam r l p a * gam s q b - dgam r l q a * gam s p b)) := by
        intro l
        rw [hc_g q l b, hc_g p l b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hx]
      rw [hsplit2]
      conv_lhs =>
        arg 1
        rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    have hs4 : (∑ l : Fin 4, (dg q a l * dgam r l p b - dg p a l * dgam r l q b)) =
        ∑ s : Fin 4, g a s * ∑ l : Fin 4, (gam s q l * dgam r l p b - gam s p l * dgam r l q b) +
        ∑ l : Fin 4, ∑ s : Fin 4, g s l * (dgam r l p b * gam s q a - dgam r l q b * gam s p a) := by
      have hx : ∀ l : Fin 4, dg q a l * dgam r l p b - dg p a l * dgam r l q b =
          ∑ s : Fin 4, (g a s * (gam s q l * dgam r l p b - gam s p l * dgam r l q b) +
            g s l * (dgam r l p b * gam s q a - dgam r l q b * gam s p a)) := by
        intro l
        rw [hc_g q a l, hc_g p a l, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hx]
      rw [hsplit2]
      conv_lhs =>
        arg 1
        rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    have hcross_r :
        (∑ l : Fin 4, ∑ s : Fin 4, (dg r l s * (gam l p a * gam s q b - gam l q a * gam s p b) +
          g l s * (gam l p a * dgam r s q b - gam l q a * dgam r s p b))) +
        (∑ l : Fin 4, ∑ s : Fin 4, (dg r s l * (gam l p b * gam s q a - gam l q b * gam s p a) +
          g s l * (gam l p b * dgam r s q a - gam l q b * dgam r s p a))) +
        (∑ l : Fin 4, ∑ s : Fin 4, g l s * (dgam r l p a * gam s q b - dgam r l q a * gam s p b)) +
        (∑ l : Fin 4, ∑ s : Fin 4, g s l * (dgam r l p b * gam s q a - dgam r l q b * gam s p a)) = 0 := by
      conv_lhs =>
        arg 1; arg 1; arg 2
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun s _ => ?_
      ring
    rw [hs1, hs2, hs3, hs4] at hdiff
    have hblk1 :
        (∑ rho : Fin 4, (dg r a rho * (dgam p rho q b - dgam q rho p b) +
          g a rho * (d2gam r p rho q b - d2gam r q rho p b))) +
        (∑ rho : Fin 4, (dg r b rho * (dgam p rho q a - dgam q rho p a) +
          g b rho * (d2gam r p rho q a - d2gam r q rho p a))) =
        -((∑ l : Fin 4, (dg r l b * (dgam q l p a - dgam p l q a) +
            dg r a l * (dgam q l p b - dgam p l q b))) +
          (∑ l : Fin 4, (g l b * (d2gam r q l p a - d2gam r p l q a) +
            g a l * (d2gam r q l p b - d2gam r p l q b)))) := by
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hg_sym b l, hdg_sym r b l]
      ring
    have hblk2 :
        (∑ rho : Fin 4, ∑ l : Fin 4,
          (dg r a rho * (gam rho p l * gam l q b - gam rho q l * gam l p b) +
           g a rho * (dgam r rho p l * gam l q b + gam rho p l * dgam r l q b -
             dgam r rho q l * gam l p b - gam rho q l * dgam r l p b))) +
        (∑ rho : Fin 4, ∑ l : Fin 4,
          (dg r b rho * (gam rho p l * gam l q a - gam rho q l * gam l p a) +
           g b rho * (dgam r rho p l * gam l q a + gam rho p l * dgam r l q a -
             dgam r rho q l * gam l p a - gam rho q l * dgam r l p a))) =
        -((∑ s : Fin 4, (dg r s b * ∑ l : Fin 4, (gam s q l * gam l p a - gam s p l * gam l q a) +
            g s b * ∑ l : Fin 4, (dgam r s q l * gam l p a - dgam r s p l * gam l q a))) +
          (∑ s : Fin 4, (dg r a s * ∑ l : Fin 4, (gam s q l * gam l p b - gam s p l * gam l q b) +
            g a s * ∑ l : Fin 4, (dgam r s q l * gam l p b - dgam r s p l * gam l q b))) +
          (∑ s : Fin 4, g s b * ∑ l : Fin 4, (gam s q l * dgam r l p a - gam s p l * dgam r l q a)) +
          (∑ s : Fin 4, g a s * ∑ l : Fin 4, (gam s q l * dgam r l p b - gam s p l * dgam r l q b))) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      conv_rhs =>
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hg_sym b s, hdg_sym r b s]
      ring
    have hblk1' :
        (∑ rho : Fin 4, (dg r a rho * (dgam p rho q b - dgam q rho p b) +
          g a rho * (d2gam r p rho q b - d2gam r q rho p b))) +
        (∑ rho : Fin 4, (dg r b rho * (dgam p rho q a - dgam q rho p a) +
          g b rho * (d2gam r p rho q a - d2gam r q rho p a))) =
        -((∑ l : Fin 4, dg r l b * (dgam q l p a - dgam p l q a) +
           ∑ l : Fin 4, dg r a l * (dgam q l p b - dgam p l q b)) +
          (∑ l : Fin 4, g l b * (d2gam r q l p a - d2gam r p l q a) +
           ∑ l : Fin 4, g a l * (d2gam r q l p b - d2gam r p l q b))) := by
      rw [hblk1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hdiff, hcross_r, hblk1', hblk2]
  -- Now lower covDerivRiem4 and check the extra Christoffel terms match symmetric cancellation:
  have hcov_eq : ∀ a' b' : Fin 4,
      covDerivRiem4Down g gam dgam d2gam r a' b' p q =
      (∑ rho : Fin 4, (dg r a' rho * riemann4 gam dgam rho b' p q +
        g a' rho * dRiemann4 gam dgam d2gam r rho b' p q)) -
      (∑ lam : Fin 4, gam lam r a' * riemannDown4 g gam dgam lam b' p q) -
      (∑ lam : Fin 4, gam lam r b' * riemannDown4 g gam dgam a' lam p q) -
      (∑ lam : Fin 4, gam lam r p * riemannDown4 g gam dgam a' b' lam q) -
      (∑ lam : Fin 4, gam lam r q * riemannDown4 g gam dgam a' b' p lam) := by
    intro a' b'
    unfold covDerivRiem4Down covDerivRiem4 riemannDown4
    have hmul_sum : ∀ f : Fin 4 → Fin 4 → ℝ,
        (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, f rho lam) =
        ∑ lam : Fin 4, ∑ rho : Fin 4, g a' rho * f rho lam := by
      intro f; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => by rw [Finset.mul_sum]
    have hdg_a : (∑ rho : Fin 4, dg r a' rho * riemann4 gam dgam rho b' p q) =
        (∑ rho : Fin 4, ∑ lam : Fin 4, g lam rho * gam lam r a' * riemann4 gam dgam rho b' p q) +
        (∑ rho : Fin 4, ∑ lam : Fin 4, g a' lam * gam lam r rho * riemann4 gam dgam rho b' p q) := by
      have hx : ∀ rho : Fin 4, dg r a' rho * riemann4 gam dgam rho b' p q =
          ∑ lam : Fin 4, (g lam rho * gam lam r a' * riemann4 gam dgam rho b' p q +
            g a' lam * gam lam r rho * riemann4 gam dgam rho b' p q) := by
        intro rho
        rw [covDeriv_g_zero hg_sym hinv hdg_sym r a' rho, Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam _ => by ring
      simp_rw [hx, Finset.sum_add_distrib]
    have ht_a : (∑ lam : Fin 4, gam lam r a' * ∑ rho : Fin 4, g lam rho * riemann4 gam dgam rho b' p q) =
        ∑ rho : Fin 4, ∑ lam : Fin 4, g lam rho * gam lam r a' * riemann4 gam dgam rho b' p q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rho _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => by ring
    have ht_rho : (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, gam rho r lam * riemann4 gam dgam lam b' p q) =
        ∑ rho : Fin 4, ∑ lam : Fin 4, g a' lam * gam lam r rho * riemann4 gam dgam rho b' p q := by
      rw [hmul_sum]
      refine Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun lam _ => by ring
    have ht_b : (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, gam lam r b' * riemann4 gam dgam rho lam p q) =
        ∑ lam : Fin 4, gam lam r b' * ∑ rho : Fin 4, g a' rho * riemann4 gam dgam rho lam p q := by
      rw [hmul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rho _ => by ring
    have ht_p : (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, gam lam r p * riemann4 gam dgam rho b' lam q) =
        ∑ lam : Fin 4, gam lam r p * ∑ rho : Fin 4, g a' rho * riemann4 gam dgam rho b' lam q := by
      rw [hmul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rho _ => by ring
    have ht_q : (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, gam lam r q * riemann4 gam dgam rho b' p lam) =
        ∑ lam : Fin 4, gam lam r q * ∑ rho : Fin 4, g a' rho * riemann4 gam dgam rho b' p lam := by
      rw [hmul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rho _ => by ring
    have hg_split : (∑ rho : Fin 4, g a' rho *
        (dRiemann4 gam dgam d2gam r rho b' p q +
         ∑ lam : Fin 4, gam rho r lam * riemann4 gam dgam lam b' p q -
         ∑ lam : Fin 4, gam lam r b' * riemann4 gam dgam rho lam p q -
         ∑ lam : Fin 4, gam lam r p * riemann4 gam dgam rho b' lam q -
         ∑ lam : Fin 4, gam lam r q * riemann4 gam dgam rho b' p lam)) =
        (∑ rho : Fin 4, g a' rho * dRiemann4 gam dgam d2gam r rho b' p q) +
        (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, gam rho r lam * riemann4 gam dgam lam b' p q) -
        (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, gam lam r b' * riemann4 gam dgam rho lam p q) -
        (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, gam lam r p * riemann4 gam dgam rho b' lam q) -
        (∑ rho : Fin 4, g a' rho * ∑ lam : Fin 4, gam lam r q * riemann4 gam dgam rho b' p lam) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    change (∑ rho : Fin 4, g a' rho *
        (dRiemann4 gam dgam d2gam r rho b' p q +
         ∑ lam : Fin 4, gam rho r lam * riemann4 gam dgam lam b' p q -
         ∑ lam : Fin 4, gam lam r b' * riemann4 gam dgam rho lam p q -
         ∑ lam : Fin 4, gam lam r p * riemann4 gam dgam rho b' lam q -
         ∑ lam : Fin 4, gam lam r q * riemann4 gam dgam rho b' p lam)) = _
    rw [hg_split, Finset.sum_add_distrib, hdg_a, ht_a, ht_rho, ht_b, ht_p, ht_q]
    ring
  have hR_skew : ∀ x y u v : Fin 4,
      riemannDown4 g gam dgam x y u v + riemannDown4 g gam dgam y x u v = 0 :=
    riemannDown4_skew_first_two hg_sym hinv hdg_sym hd2g_sym hd2g_comm
  rw [hcov_eq a b, hcov_eq b a]
  have hp_skew : (∑ lam : Fin 4, gam lam r p * riemannDown4 g gam dgam a b lam q) +
      (∑ lam : Fin 4, gam lam r p * riemannDown4 g gam dgam b a lam q) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun lam _ => ?_
    have hk := hR_skew a b lam q
    calc gam lam r p * riemannDown4 g gam dgam a b lam q +
          gam lam r p * riemannDown4 g gam dgam b a lam q
        = gam lam r p * (riemannDown4 g gam dgam a b lam q + riemannDown4 g gam dgam b a lam q) := by ring
      _ = 0 := by rw [hk, mul_zero]
  have hq_skew : (∑ lam : Fin 4, gam lam r q * riemannDown4 g gam dgam a b p lam) +
      (∑ lam : Fin 4, gam lam r q * riemannDown4 g gam dgam b a p lam) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun lam _ => ?_
    have hk := hR_skew a b p lam
    calc gam lam r q * riemannDown4 g gam dgam a b p lam +
          gam lam r q * riemannDown4 g gam dgam b a p lam
        = gam lam r q * (riemannDown4 g gam dgam a b p lam + riemannDown4 g gam dgam b a p lam) := by ring
      _ = 0 := by rw [hk, mul_zero]
  have hab_skew1 : (∑ lam : Fin 4, gam lam r a * riemannDown4 g gam dgam lam b p q) +
      (∑ lam : Fin 4, gam lam r a * riemannDown4 g gam dgam b lam p q) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun lam _ => ?_
    have hk := hR_skew lam b p q
    calc gam lam r a * riemannDown4 g gam dgam lam b p q +
          gam lam r a * riemannDown4 g gam dgam b lam p q
        = gam lam r a * (riemannDown4 g gam dgam lam b p q + riemannDown4 g gam dgam b lam p q) := by ring
      _ = 0 := by rw [hk, mul_zero]
  have hab_skew2 : (∑ lam : Fin 4, gam lam r b * riemannDown4 g gam dgam a lam p q) +
      (∑ lam : Fin 4, gam lam r b * riemannDown4 g gam dgam lam a p q) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun lam _ => ?_
    have hk := hR_skew a lam p q
    calc gam lam r b * riemannDown4 g gam dgam a lam p q +
          gam lam r b * riemannDown4 g gam dgam lam a p q
        = gam lam r b * (riemannDown4 g gam dgam a lam p q + riemannDown4 g gam dgam lam a p q) := by ring
      _ = 0 := by rw [hk, mul_zero]
  linarith

private lemma covDerivRiem4_down_pair_sym {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d3g : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a) (hinv : g * gInv = 1)
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a)
    (hd2g_comm : ∀ p q a b : Fin 4, d2g p q a b = d2g q p a b)
    (hd3g_sym : ∀ r p q a b : Fin 4, d3g r p q a b = d3g r p q b a)
    (hd3g_comm23 : ∀ r p q a b : Fin 4, d3g r p q a b = d3g r q p a b)
    (r a b c d : Fin 4) :
    covDerivRiem4Down g (koszul4 gInv dg) (dkoszul4 gInv dg d2g) (d2koszul4 gInv dg d2g d3g) r a b c d =
      covDerivRiem4Down g (koszul4 gInv dg) (dkoszul4 gInv dg d2g) (d2koszul4 gInv dg d2g d3g) r c d a b := by
  let gam := koszul4 gInv dg
  let dgam := dkoszul4 gInv dg d2g
  let d2gam := d2koszul4 gInv dg d2g d3g
  let CR := covDerivRiem4Down g gam dgam d2gam r
  have hs34 : ∀ p q u v, CR p q v u = -CR p q u v := by
    intro p q u v
    dsimp [CR, covDerivRiem4Down]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun rho _ => ?_
    have hsk := covDerivRiem4_skew_34 (gamma := gam) (dgamma := dgam) (d2gamma := d2gam) r rho q u v
    rw [hsk]
    ring
  have hs12 : ∀ p q u v, CR q p u v = -CR p q u v := fun p q u v => by
    have h := covDerivRiem4_down_skew_first_two hg_sym hinv hdg_sym hd2g_sym hd2g_comm
      hd3g_sym hd3g_comm23 r p q u v
    linarith
  have hcyc : ∀ p q u v, CR p q u v + CR p u v q + CR p v q u = 0 := by
    intro p q u v
    dsimp [CR, covDerivRiem4Down]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun rho _ => ?_
    have hgsym : ∀ l a b : Fin 4, gam l a b = gam l b a := koszul_sym_23 gInv hdg_sym
    have hdgsym : ∀ p l a b : Fin 4, dgam p l a b = dgam p l b a :=
      dkoszul4_sym_34 gInv hdg_sym hd2g_sym
    have hd2g_sym45 : ∀ p q l a b : Fin 4, d2gam p q l a b = d2gam p q l b a :=
      d2koszul4_sym_45 gInv hdg_sym hd2g_sym hd3g_sym
    have hcr_cyc : covDerivRiem4 gam dgam d2gam r rho q u v +
        covDerivRiem4 gam dgam d2gam r rho u v q +
        covDerivRiem4 gam dgam d2gam r rho v q u = 0 := by
      unfold covDerivRiem4 dRiemann4
      have hd_cyc : (d2gam r u rho v q - d2gam r v rho u q) +
          (d2gam r v rho q u - d2gam r q rho v u) +
          (d2gam r q rho u v - d2gam r u rho q v) = 0 := by
        rw [hd2g_sym45 r u rho v q, hd2g_sym45 r v rho q u, hd2g_sym45 r q rho u v]
        ring
      have hdg_cyc :
          (∑ lam : Fin 4, (dgam r rho u lam * gam lam v q + gam rho u lam * dgam r lam v q -
            dgam r rho v lam * gam lam u q - gam rho v lam * dgam r lam u q)) +
          (∑ lam : Fin 4, (dgam r rho v lam * gam lam q u + gam rho v lam * dgam r lam q u -
            dgam r rho q lam * gam lam v u - gam rho q lam * dgam r lam v u)) +
          (∑ lam : Fin 4, (dgam r rho q lam * gam lam u v + gam rho q lam * dgam r lam u v -
            dgam r rho u lam * gam lam q v - gam rho u lam * dgam r lam q v)) = 0 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun lam _ => ?_
        rw [hgsym lam v q, hgsym lam u q, hgsym lam u v, hdgsym r lam v q, hdgsym r lam u q, hdgsym r lam u v]
        ring
      have hgam_lam :
          (∑ lam : Fin 4, gam rho r lam * (riemann4 gam dgam lam q u v +
            riemann4 gam dgam lam u v q + riemann4 gam dgam lam v q u)) = 0 :=
        Finset.sum_eq_zero fun lam _ => by rw [riemann4_cyclic hgsym hdgsym lam q u v, mul_zero]
      have hgam_1 : (∑ lam : Fin 4, gam lam r q * riemann4 gam dgam rho lam u v) +
          (∑ lam : Fin 4, gam lam r u * riemann4 gam dgam rho lam v q) +
          (∑ lam : Fin 4, gam lam r v * riemann4 gam dgam rho lam q u) +
          ((∑ lam : Fin 4, gam lam r u * riemann4 gam dgam rho q lam v) +
           (∑ lam : Fin 4, gam lam r v * riemann4 gam dgam rho u lam q) +
           (∑ lam : Fin 4, gam lam r q * riemann4 gam dgam rho v lam u)) +
          ((∑ lam : Fin 4, gam lam r v * riemann4 gam dgam rho q u lam) +
           (∑ lam : Fin 4, gam lam r q * riemann4 gam dgam rho u v lam) +
           (∑ lam : Fin 4, gam lam r u * riemann4 gam dgam rho v q lam)) = 0 := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun lam _ => ?_
        have hq := riemann4_cyclic hgsym hdgsym rho lam u v
        have hu := riemann4_cyclic hgsym hdgsym rho lam v q
        have hv := riemann4_cyclic hgsym hdgsym rho lam q u
        linear_combination gam lam r q * hq + gam lam r u * hu + gam lam r v * hv
      simp only [mul_add, Finset.sum_add_distrib] at hgam_lam
      linarith
    calc g p rho * covDerivRiem4 gam dgam d2gam r rho q u v +
          g p rho * covDerivRiem4 gam dgam d2gam r rho u v q +
          g p rho * covDerivRiem4 gam dgam d2gam r rho v q u
        = g p rho * (covDerivRiem4 gam dgam d2gam r rho q u v +
            covDerivRiem4 gam dgam d2gam r rho u v q +
            covDerivRiem4 gam dgam d2gam r rho v q u) := by ring
      _ = 0 := by rw [hcr_cyc, mul_zero]
  have e1 := hcyc a b c d
  have e2 := hcyc b c d a
  have e3 := hcyc c d a b
  have e4 := hcyc d a b c
  have h12 : CR a c d b = -CR c a d b := by linarith [hs12 a c d b]
  have h13 : CR a d b c = -CR d a b c := by linarith [hs12 a d b c]
  have h21 : CR b c d a = -CR c b d a := by linarith [hs12 b c d a]
  have h22 : CR b d a c = -CR b d c a := hs34 b d c a
  have h23 : CR b a c d = -CR a b c d := hs12 a b c d
  have h32 : CR c a b d = -CR a c b d := hs12 a c b d
  have h33 : CR c b d a = -CR c b a d := hs34 c b a d
  have h42 : CR d b c a = -CR b d c a := hs12 b d c a
  have h43 : CR d c a b = -CR c d a b := hs12 c d a b
  have h_ac : CR a c b d = -CR a c d b := hs34 a c d b
  have h_ca_ad : CR c a d b = -CR c a b d := hs34 c a b d
  have h_cb_ad : CR c b a d = -CR b c a d := hs12 b c a d
  linarith

private lemma bianchi_contracted_abstract {g gInv : Matrix (Fin 4) (Fin 4) ℝ}
    {dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d3g : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hg_sym : ∀ a b : Fin 4, g a b = g b a)
    (hgInv_sym : ∀ a b : Fin 4, gInv a b = gInv b a)
    (hinv : g * gInv = 1)
    (hdg_sym : ∀ p a b : Fin 4, dg p a b = dg p b a)
    (hd2g_sym : ∀ p q a b : Fin 4, d2g p q a b = d2g p q b a)
    (hd2g_comm : ∀ p q a b : Fin 4, d2g p q a b = d2g q p a b)
    (hd3g_sym : ∀ r p q a b : Fin 4, d3g r p q a b = d3g r p q b a)
    (hd3g_comm12 : ∀ p q r a b : Fin 4, d3g p q r a b = d3g q p r a b)
    (hd3g_comm23 : ∀ r p q a b : Fin 4, d3g r p q a b = d3g r q p a b)
    (nu : Fin 4) :
    let gam := koszul4 gInv dg
    let dgI := dgInvOfDg gInv dg
    let dgam := dkoszul4 gInv dg d2g
    let d2gam := d2koszul4 gInv dg d2g d3g
    divCov2Down4 gInv gam (einstein4 g gInv gam dgam)
      (deinstein4 g gInv dg dgI gam dgam d2gam) nu = 0 := by
  intro gam dgI dgam d2gam
  have hinvL : gInv * g = 1 := mul_left_eq_one_of_sym hg_sym hgInv_sym hinv
  have hgsym : ∀ l a b : Fin 4, gam l a b = gam l b a := koszul_sym_23 gInv hdg_sym
  have hdgsym : ∀ p l a b : Fin 4, dgam p l a b = dgam p l b a :=
    dkoszul4_sym_34 gInv hdg_sym hd2g_sym
  have hd2g_comm_k : ∀ p q l a b : Fin 4, d2gam p q l a b = d2gam q p l a b :=
    d2koszul4_comm hd2g_comm hd3g_comm12
  let R := ricci4 gam dgam
  let dR := dricci4 gam dgam d2gam
  have hR_eq : ∀ m n : Fin 4, R m n = ∑ lam : Fin 4, riemann4 gam dgam lam m lam n :=
    ricci4_eq_sum_riemann4 hgsym hdgsym
  have hR_sym : ∀ m n : Fin 4, R m n = R n m := by
    intro m n
    rw [hR_eq m n, hR_eq n m]
    have h1 : ∀ a b c d : Fin 4, riemann4 gam dgam a b c d =
        ∑ l : Fin 4, gInv a l * riemannDown4 g gam dgam l b c d := by
      intro a b c d
      unfold riemannDown4
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hs : (∑ rho : Fin 4, ∑ l : Fin 4, gInv a l * (g l rho * riemann4 gam dgam rho b c d)) =
          ∑ rho : Fin 4, (∑ l : Fin 4, gInv a l * g l rho) * riemann4 gam dgam rho b c d := by
        refine Finset.sum_congr rfl fun rho _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hs, sum_kron_left hinvL (fun rho => riemann4 gam dgam rho b c d) a]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun lam _ => ?_
    dsimp only [gam, dgam]
    rw [hgInv_sym lam l, riemannDown4_pair_sym hg_sym hinv hdg_sym hd2g_sym hd2g_comm l m lam n]
  have honce : ∀ p s n : Fin 4,
      covDeriv2Down4 gam R dR p s n - covDeriv2Down4 gam R dR n s p +
        ∑ r : Fin 4, covDerivRiem4 gam dgam d2gam r r s n p = 0 := by
    intro p s n
    have hsum : ∑ r : Fin 4, (covDerivRiem4 gam dgam d2gam p r s r n +
        covDerivRiem4 gam dgam d2gam r r s n p +
        covDerivRiem4 gam dgam d2gam n r s p r) = 0 :=
      Finset.sum_eq_zero fun r _ => bianchi2_cyclic_up hgsym hdgsym hd2g_comm_k p r s r n
    have hcov_r : ∀ q : Fin 4, (∑ r : Fin 4, covDerivRiem4 gam dgam d2gam q r s r n) =
        covDeriv2Down4 gam R dR q s n := by
      intro q
      unfold covDeriv2Down4 covDerivRiem4
      simp only [dR, dricci4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hc1 : (∑ r : Fin 4, ∑ lam : Fin 4, gam r q lam * riemann4 gam dgam lam s r n) =
          ∑ r : Fin 4, ∑ lam : Fin 4, gam lam q r * riemann4 gam dgam r s lam n := Finset.sum_comm
      have hc2 : (∑ r : Fin 4, ∑ lam : Fin 4, gam lam q s * riemann4 gam dgam r lam r n) =
          ∑ lam : Fin 4, gam lam q s * R lam n := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
        rw [← Finset.mul_sum, ← hR_eq lam n]
      have hc3 : (∑ r : Fin 4, ∑ lam : Fin 4, gam lam q n * riemann4 gam dgam r s r lam) =
          ∑ lam : Fin 4, gam lam q n * R s lam := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
        rw [← Finset.mul_sum, ← hR_eq s lam]
      rw [hc1, hc2, hc3]; ring
    have hcov_3 : (∑ r : Fin 4, covDerivRiem4 gam dgam d2gam n r s p r) =
        -covDeriv2Down4 gam R dR n s p := by
      have hneg : (∑ r : Fin 4, covDerivRiem4 gam dgam d2gam n r s p r) =
          -∑ r : Fin 4, covDerivRiem4 gam dgam d2gam n r s r p := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => covDerivRiem4_skew_34 n r s r p
      rw [hneg]
      have ht : (∑ r : Fin 4, covDerivRiem4 gam dgam d2gam n r s r p) =
          covDeriv2Down4 gam R dR n s p := by
        unfold covDeriv2Down4 covDerivRiem4
        simp only [dR, dricci4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hc1 : (∑ r : Fin 4, ∑ lam : Fin 4, gam r n lam * riemann4 gam dgam lam s r p) =
            ∑ r : Fin 4, ∑ lam : Fin 4, gam lam n r * riemann4 gam dgam r s lam p := Finset.sum_comm
        have hc2 : (∑ r : Fin 4, ∑ lam : Fin 4, gam lam n s * riemann4 gam dgam r lam r p) =
            ∑ lam : Fin 4, gam lam n s * R lam p := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
          rw [← Finset.mul_sum, ← hR_eq lam p]
        have hc3 : (∑ r : Fin 4, ∑ lam : Fin 4, gam lam n p * riemann4 gam dgam r s r lam) =
            ∑ lam : Fin 4, gam lam n p * R s lam := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
          rw [← Finset.mul_sum, ← hR_eq s lam]
        rw [hc1, hc2, hc3]; ring
      rw [ht]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcov_r p, hcov_3] at hsum
    linarith
  have hR_cov_id : ∀ q a' n' : Fin 4,
      (∑ r : Fin 4, covDerivRiem4 gam dgam d2gam q r a' r n') =
      covDeriv2Down4 gam R dR q a' n' := by
    intro q a' n'
    unfold covDeriv2Down4 covDerivRiem4
    simp only [dR, dricci4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hc1 : (∑ r : Fin 4, ∑ lam : Fin 4, gam r q lam * riemann4 gam dgam lam a' r n') =
        ∑ r : Fin 4, ∑ lam : Fin 4, gam lam q r * riemann4 gam dgam r a' lam n' := Finset.sum_comm
    have hc2 : (∑ r : Fin 4, ∑ lam : Fin 4, gam lam q a' * riemann4 gam dgam r lam r n') =
        ∑ lam : Fin 4, gam lam q a' * R lam n' := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← Finset.mul_sum, ← hR_eq lam n']
    have hc3 : (∑ r : Fin 4, ∑ lam : Fin 4, gam lam q n' * riemann4 gam dgam r a' r lam) =
        ∑ lam : Fin 4, gam lam q n' * R a' lam := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← Finset.mul_sum, ← hR_eq a' lam]
    rw [hc1, hc2, hc3]; ring
  have hcontract2 : (∑ p : Fin 4, ∑ s : Fin 4, gInv p s * covDeriv2Down4 gam R dR nu s p) =
      dricciScalar4 gInv dgI R dR nu := by
    unfold covDeriv2Down4 dricciScalar4
    have hterm : ∀ l a : Fin 4, dgI nu l a * R l a + gInv l a * dR nu l a =
        gInv l a * dR nu l a - ∑ s : Fin 4, (gam l nu s * gInv s a * R l a + gam a nu s * gInv l s * R l a) := by
      intro l a
      have h0 := covDeriv_gInv_zero hg_sym hgInv_sym hinv hdg_sym nu l a
      change dgI nu l a + ∑ s : Fin 4, gam l nu s * gInv s a +
        ∑ s : Fin 4, gam a nu s * gInv l s = 0 at h0
      have hd : dgI nu l a = -∑ s : Fin 4, (gam l nu s * gInv s a + gam a nu s * gInv l s) := by
        rw [add_assoc, ← Finset.sum_add_distrib] at h0
        linarith
      have hmul : (∑ s : Fin 4, (gam l nu s * gInv s a + gam a nu s * gInv l s)) * R l a =
          ∑ s : Fin 4, (gam l nu s * gInv s a * R l a + gam a nu s * gInv l s * R l a) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hd, neg_mul, hmul]
      ring
    simp_rw [hterm, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ht1 : (∑ p : Fin 4, ∑ s : Fin 4, gInv p s * dR nu s p) =
        ∑ l : Fin 4, ∑ a : Fin 4, gInv l a * dR nu l a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
      rw [hgInv_sym s p]
    have ht2 : (∑ p : Fin 4, ∑ s : Fin 4, ∑ lam : Fin 4, gInv p s * (gam lam nu s * R lam p)) =
        ∑ l : Fin 4, ∑ a : Fin 4, ∑ s : Fin 4, gam l nu s * gInv s a * R l a := by
      have hs1 : ∀ p : Fin 4, (∑ s : Fin 4, ∑ lam : Fin 4, gInv p s * (gam lam nu s * R lam p)) =
          ∑ lam : Fin 4, ∑ s : Fin 4, gam lam nu s * gInv s p * R lam p := by
        intro p; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hgInv_sym p s]; ring
      simp_rw [hs1]
      exact Finset.sum_comm
    have ht3 : (∑ p : Fin 4, ∑ s : Fin 4, ∑ lam : Fin 4, gInv p s * (gam lam nu p * R s lam)) =
        ∑ l : Fin 4, ∑ a : Fin 4, ∑ s : Fin 4, gam a nu s * gInv l s * R l a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hgInv_sym s l]; ring
    rw [ht1, ht2, ht3]
    ring
  have hcontract3 : (∑ p : Fin 4, ∑ s : Fin 4, ∑ r : Fin 4,
        gInv p s * covDerivRiem4 gam dgam d2gam r r s nu p) =
      divCov2Down4 gInv gam R dR nu := by
    have hraise : ∀ r a b c d : Fin 4,
        covDerivRiem4 gam dgam d2gam r a b c d =
          ∑ l : Fin 4, gInv a l * covDerivRiem4Down g gam dgam d2gam r l b c d := by
      intro r a b c d
      unfold covDerivRiem4Down
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hs : (∑ rho : Fin 4, ∑ l : Fin 4, gInv a l * (g l rho * covDerivRiem4 gam dgam d2gam r rho b c d)) =
          ∑ rho : Fin 4, (∑ l : Fin 4, gInv a l * g l rho) * covDerivRiem4 gam dgam d2gam r rho b c d := by
        refine Finset.sum_congr rfl fun rho _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hs, sum_kron_left hinvL (fun rho => covDerivRiem4 gam dgam d2gam r rho b c d) a]
    have hflip : ∀ r a s n p : Fin 4,
        covDerivRiem4Down g gam dgam d2gam r a s n p =
          covDerivRiem4Down g gam dgam d2gam r s a p n := by
      intro r a s n p
      have hp1 := covDerivRiem4_down_pair_sym hg_sym hinv hdg_sym hd2g_sym hd2g_comm
        hd3g_sym hd3g_comm23 r a s n p
      have hsk1 := covDerivRiem4_down_skew_first_two hg_sym hinv hdg_sym hd2g_sym hd2g_comm
        hd3g_sym hd3g_comm23 r n p a s
      have hsk2 : covDerivRiem4Down g gam dgam d2gam r p n s a =
          -covDerivRiem4Down g gam dgam d2gam r p n a s := by
        unfold covDerivRiem4Down
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun rho _ => ?_
        have hsk := covDerivRiem4_skew_34 (gamma := gam) (dgamma := dgam) (d2gamma := d2gam) r rho n a s
        rw [hsk]
        ring
      have hp2 := covDerivRiem4_down_pair_sym hg_sym hinv hdg_sym hd2g_sym hd2g_comm
        hd3g_sym hd3g_comm23 r p n s a
      linarith
    have hstep1 : (∑ p : Fin 4, ∑ s : Fin 4, ∑ r : Fin 4,
          gInv p s * covDerivRiem4 gam dgam d2gam r r s nu p) =
        ∑ r : Fin 4, ∑ a : Fin 4, gInv r a *
          ∑ p : Fin 4, ∑ s : Fin 4, gInv p s * covDerivRiem4Down g gam dgam d2gam r s a p nu := by
      have hsub : ∀ p s r : Fin 4, gInv p s * covDerivRiem4 gam dgam d2gam r r s nu p =
          ∑ a : Fin 4, gInv r a * (gInv p s * covDerivRiem4Down g gam dgam d2gam r s a p nu) := by
        intro p s r
        rw [hraise r r s nu p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hflip r a s nu p]; ring
      simp_rw [hsub]
      conv_rhs => simp only [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm
    have hstep2 : ∀ r a : Fin 4,
        (∑ p : Fin 4, ∑ s : Fin 4, gInv p s * covDerivRiem4Down g gam dgam d2gam r s a p nu) =
          covDeriv2Down4 gam R dR r a nu := by
      intro r a
      have hex : ∀ p : Fin 4, (∑ s : Fin 4, gInv p s * covDerivRiem4Down g gam dgam d2gam r s a p nu) =
          covDerivRiem4 gam dgam d2gam r p a p nu := by
        intro p
        unfold covDerivRiem4Down
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hs : (∑ rho : Fin 4, ∑ s : Fin 4, gInv p s * (g s rho * covDerivRiem4 gam dgam d2gam r rho a p nu)) =
            ∑ rho : Fin 4, (∑ s : Fin 4, gInv p s * g s rho) * covDerivRiem4 gam dgam d2gam r rho a p nu := by
          refine Finset.sum_congr rfl fun rho _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hs, sum_kron_left hinvL (fun rho => covDerivRiem4 gam dgam d2gam r rho a p nu) p]
      simp_rw [hex]
      exact hR_cov_id r a nu
    rw [hstep1]
    simp_rw [hstep2]
    rfl
  have htwo : 2 * divCov2Down4 gInv gam R dR nu = dricciScalar4 gInv dgI R dR nu := by
    have hsum_all : (∑ p : Fin 4, ∑ s : Fin 4, gInv p s *
        (covDeriv2Down4 gam R dR p s nu - covDeriv2Down4 gam R dR nu s p +
          ∑ r : Fin 4, covDerivRiem4 gam dgam d2gam r r s nu p)) = 0 :=
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => by
        rw [honce p s nu, mul_zero]
    have hsplit_all : (∑ p : Fin 4, ∑ s : Fin 4, gInv p s *
          (covDeriv2Down4 gam R dR p s nu - covDeriv2Down4 gam R dR nu s p +
            ∑ r : Fin 4, covDerivRiem4 gam dgam d2gam r r s nu p)) =
        divCov2Down4 gInv gam R dR nu -
          (∑ p : Fin 4, ∑ s : Fin 4, gInv p s * covDeriv2Down4 gam R dR nu s p) +
          (∑ p : Fin 4, ∑ s : Fin 4, ∑ r : Fin 4, gInv p s * covDerivRiem4 gam dgam d2gam r r s nu p) := by
      simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rfl
    rw [hsplit_all, hcontract2, hcontract3] at hsum_all
    linarith
  -- Now finish `divCov2Down4` of `einstein4 = R - (1/2) g R_scalar`:
  let Rsc := ricciScalar4 gInv R
  let dRsc := dricciScalar4 gInv dgI R dR
  have hcov_g : ∀ p rho n : Fin 4,
      covDeriv2Down4 gam (fun m k => g m k * Rsc) (fun a m k => dg a m k * Rsc + g m k * dRsc a) p rho n =
        g rho n * dRsc p := by
    intro p rho n
    unfold covDeriv2Down4
    have hc : dg p rho n = ∑ l : Fin 4, (g l n * gam l p rho + g rho l * gam l p n) :=
      covDeriv_g_zero hg_sym hinv hdg_sym p rho n
    have hsum1 : (∑ lam : Fin 4, gam lam p rho * (g lam n * Rsc)) =
        (∑ lam : Fin 4, g lam n * gam lam p rho) * Rsc := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun lam _ => by ring
    have hsum2 : (∑ lam : Fin 4, gam lam p n * (g rho lam * Rsc)) =
        (∑ lam : Fin 4, g rho lam * gam lam p n) * Rsc := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun lam _ => by ring
    dsimp only
    rw [hsum1, hsum2, hc, Finset.sum_add_distrib]
    ring
  have hdiv_g : (∑ p : Fin 4, ∑ rho : Fin 4, gInv p rho *
        covDeriv2Down4 gam (fun m k => g m k * Rsc) (fun a m k => dg a m k * Rsc + g m k * dRsc a) p rho nu) =
      dRsc nu := by
    simp_rw [hcov_g]
    have hswap : (∑ p : Fin 4, ∑ rho : Fin 4, gInv p rho * (g rho nu * dRsc p)) =
        ∑ p : Fin 4, (∑ rho : Fin 4, gInv p rho * g rho nu) * dRsc p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun rho _ => by ring
    rw [hswap, sum_kron_right hinvL dRsc nu]
  unfold divCov2Down4 covDeriv2Down4 einstein4 deinstein4
  have hlin : (∑ alpha : Fin 4, ∑ rho : Fin 4, gInv alpha rho *
        (dR alpha rho nu - (1 / 2 : ℝ) * (dg alpha rho nu * Rsc + g rho nu * dRsc alpha) -
          ∑ lam : Fin 4, gam lam alpha rho * (R lam nu - (1 / 2 : ℝ) * g lam nu * Rsc) -
          ∑ lam : Fin 4, gam lam alpha nu * (R rho lam - (1 / 2 : ℝ) * g rho lam * Rsc))) =
      divCov2Down4 gInv gam R dR nu - (1 / 2 : ℝ) *
        (∑ p : Fin 4, ∑ rho : Fin 4, gInv p rho *
          covDeriv2Down4 gam (fun m k => g m k * Rsc)
            (fun a m k => dg a m k * Rsc + g m k * dRsc a) p rho nu) := by
    unfold divCov2Down4 covDeriv2Down4
    dsimp only
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun alpha _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun rho _ => ?_
    simp only [Finset.mul_sum, mul_sub, mul_add, Finset.sum_sub_distrib]
    have hs1 : (∑ lam : Fin 4, gInv alpha rho * (gam lam alpha rho * (1 / 2 * g lam nu * Rsc))) =
        ∑ lam : Fin 4, 1 / 2 * (gInv alpha rho * (gam lam alpha rho * (g lam nu * Rsc))) :=
      Finset.sum_congr rfl fun lam _ => by ring
    have hs2 : (∑ lam : Fin 4, gInv alpha rho * (gam lam alpha nu * (1 / 2 * g rho lam * Rsc))) =
        ∑ lam : Fin 4, 1 / 2 * (gInv alpha rho * (gam lam alpha nu * (g rho lam * Rsc))) :=
      Finset.sum_congr rfl fun lam _ => by ring
    rw [hs1, hs2]
    ring
  change (∑ alpha : Fin 4, ∑ rho : Fin 4, gInv alpha rho *
      (dR alpha rho nu - (1 / 2 : ℝ) * (dg alpha rho nu * Rsc + g rho nu * dRsc alpha) -
        ∑ lam : Fin 4, gam lam alpha rho * (R lam nu - (1 / 2 : ℝ) * g lam nu * Rsc) -
        ∑ lam : Fin 4, gam lam alpha nu * (R rho lam - (1 / 2 : ℝ) * g rho lam * Rsc))) = 0
  rw [hlin, hdiv_g]
  change divCov2Down4 gInv gam R dR nu - (1 / 2 : ℝ) * dricciScalar4 gInv dgI R dR nu = 0
  linarith

private lemma hasDerivAt_matrix_inv_of_mul {M MInv : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {dM : Matrix (Fin 4) (Fin 4) ℝ} {s0 : ℝ}
    (h_nbhd : ∀ᶠ s in 𝓝 s0, M s * MInv s = 1)
    (h_deriv : ∀ a b : Fin 4, HasDerivAt (fun s => M s a b) (dM a b) s0)
    (a b : Fin 4) :
    HasDerivAt (fun s => MInv s a b) ((-(MInv s0 * dM * MInv s0)) a b) s0 := by
  have hs0 : M s0 * MInv s0 = 1 := h_nbhd.self_of_nhds
  have hunit : IsUnit (M s0).det := by
    have hd := congrArg Matrix.det hs0
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at hd; exact zero_ne_one hd
  have hM_cont : ContinuousAt M s0 := continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    (h_deriv i j).continuousAt
  have hInv_at : ContinuousAt Inv.inv (M s0) := by
    refine continuousAt_matrix_inv (M s0) ?_
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
      ext x; by_cases hx : x = 0 <;> simp [Ring.inverse, hx]
    rw [heq]
    exact continuousAt_inv₀ hunit.ne_zero
  have hMInv_cont : ∀ i j : Fin 4, ContinuousAt (fun s => MInv s i j) s0 := by
    intro i j
    have hev : (fun s => MInv s i j) =ᶠ[𝓝 s0] (fun s => ((M s)⁻¹) i j) := by
      filter_upwards [h_nbhd] with s hs
      rw [Matrix.inv_eq_right_inv hs]
    refine ContinuousAt.congr ?_ hev.symm
    exact ((continuousAt_apply j _).comp ((continuousAt_apply i _).comp (hInv_at.comp hM_cont)))
  rw [hasDerivAt_iff_tendsto_slope]
  have hev_slope : slope (fun s => MInv s a b) s0 =ᶠ[𝓝[≠] s0]
      fun s => -∑ i : Fin 4, ∑ j : Fin 4,
        MInv s a i * slope (fun r => M r i j) s0 s * MInv s0 j b := by
    filter_upwards [nhdsWithin_le_nhds h_nbhd] with s hs
    have hsub : MInv s - MInv s0 = -(MInv s * (M s - M s0) * MInv s0) := by
      have hunit_s : IsUnit (M s).det := isUnit_iff_ne_zero.2 fun h0 => by
        have hd := congrArg Matrix.det hs
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
        exact zero_ne_one hd
      have hL : MInv s * M s = 1 := by
        rw [← Matrix.inv_eq_right_inv hs]
        exact Matrix.nonsing_inv_mul (M s) hunit_s
      calc MInv s - MInv s0 = MInv s * (M s0 * MInv s0) - (MInv s * M s) * MInv s0 := by
            rw [hs0, hL, Matrix.mul_one, Matrix.one_mul]
        _ = -(MInv s * (M s - M s0) * MInv s0) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    have h_entry := congrFun (congrFun hsub a) b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, slope_def_module,
      smul_eq_mul] at h_entry ⊢
    rw [h_entry, mul_neg]
    congr 1
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.mul_sum]).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine Tendsto.congr' hev_slope.symm ?_
  have ht_lim : Tendsto (fun s => -∑ i : Fin 4, ∑ j : Fin 4,
        MInv s a i * slope (fun r => M r i j) s0 s * MInv s0 j b)
      (𝓝[≠] s0)
      (𝓝 (-∑ i : Fin 4, ∑ j : Fin 4, MInv s0 a i * dM i j * MInv s0 j b)) := by
    refine Tendsto.neg ?_
    refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => ?_
    have hi : Tendsto (fun s => MInv s a i) (𝓝[≠] s0) (𝓝 (MInv s0 a i)) :=
      (hMInv_cont a i).tendsto.mono_left nhdsWithin_le_nhds
    have hdm := (h_deriv i j).tendsto_slope
    exact (hi.mul hdm).mul tendsto_const_nhds
  have hlim_eq : (-∑ i : Fin 4, ∑ j : Fin 4, MInv s0 a i * dM i j * MInv s0 j b) =
      (-(MInv s0 * dM * MInv s0)) a b := by
    simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
    congr 1
    exact Finset.sum_comm
  rw [← hlim_eq]
  exact ht_lim

private lemma bianchi_contracted_hasDerivAt
    {g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {dg_fn : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2g_fn : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d3g_x : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {x : Fin 4 → ℝ}
    (hg_sym : ∀ (y : Fin 4 → ℝ) (a b : Fin 4), g y a b = g y b a)
    (hgInv_sym : ∀ (y : Fin 4 → ℝ) (a b : Fin 4), gInv y a b = gInv y b a)
    (hinv_nbhd : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), g (update4 x p s) * gInv (update4 x p s) = 1)
    (hdg_sym : ∀ (y : Fin 4 → ℝ) (q a b : Fin 4), dg_fn y q a b = dg_fn y q b a)
    (hd2g_sym : ∀ (y : Fin 4 → ℝ) (q r a b : Fin 4), d2g_fn y q r a b = d2g_fn y q r b a)
    (hd2g_comm : ∀ q r a b : Fin 4, d2g_fn x q r a b = d2g_fn x r q a b)
    (hd3g_sym : ∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x p q r b a)
    (hd3g_comm12 : ∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x q p r a b)
    (hd3g_comm23 : ∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x p r q a b)
    (hd_g : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ a b : Fin 4,
      HasDerivAt (fun u => g (update4 x p u) a b) (dg_fn (update4 x p s) p a b) s)
    (hd_dg : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ q a b : Fin 4,
      HasDerivAt (fun u => dg_fn (update4 x p u) q a b) (d2g_fn (update4 x p s) p q a b) s)
    (hd_d2g : ∀ p q r a b : Fin 4,
      HasDerivAt (fun u => d2g_fn (update4 x p u) q r a b) (d3g_x p q r a b) (x p)) :
    (∀ p mu nu : Fin 4,
      HasDerivAt (fun s =>
        let y := update4 x p s
        let gam := koszul4 (gInv y) (dg_fn y)
        let dgam := dkoszul4 (gInv y) (dg_fn y) (d2g_fn y)
        einstein4 (g y) (gInv y) gam dgam mu nu)
        (deinstein4 (g x) (gInv x) (dg_fn x) (dgInvOfDg (gInv x) (dg_fn x))
          (koszul4 (gInv x) (dg_fn x))
          (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x))
          (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x) p mu nu) (x p)) ∧
    (∀ nu : Fin 4,
      divCov2Down4 (gInv x) (koszul4 (gInv x) (dg_fn x))
        (einstein4 (g x) (gInv x) (koszul4 (gInv x) (dg_fn x))
          (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x)))
        (deinstein4 (g x) (gInv x) (dg_fn x) (dgInvOfDg (gInv x) (dg_fn x))
          (koszul4 (gInv x) (dg_fn x))
          (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x))
          (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x)) nu = 0) := by
  have hx_inv : g x * gInv x = 1 := by
    have h0 := (hinv_nbhd 0).self_of_nhds
    rw [show update4 x 0 (x 0) = x by ext j; by_cases h : j = 0 <;> simp [update4, h]] at h0
    exact h0
  have hup_self_p : ∀ p : Fin 4, update4 x p (x p) = x := fun p => by
    ext j; by_cases h : j = p <;> simp [update4, h]
  have h_inv_deriv_nbhd : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ a b : Fin 4,
      HasDerivAt (fun u => gInv (update4 x p u) a b)
        (dgInvOfDg (gInv (update4 x p s)) (dg_fn (update4 x p s)) p a b) s := by
    intro p
    have hopen : ∃ U ∈ 𝓝 (x p), IsOpen U ∧
        (∀ s ∈ U, g (update4 x p s) * gInv (update4 x p s) = 1) ∧
        (∀ s ∈ U, ∀ a b : Fin 4,
          HasDerivAt (fun u => g (update4 x p u) a b) (dg_fn (update4 x p s) p a b) s) := by
      rcases (nhds_basis_opens (x p)).mem_iff.1 ((hinv_nbhd p).and (hd_g p)) with
        ⟨U, ⟨hs0, hUo⟩, hsub⟩
      exact ⟨U, hUo.mem_nhds hs0, hUo, fun s hs => (hsub hs).1, fun s hs => (hsub hs).2⟩
    rcases hopen with ⟨U, hU_nhds, hUo, hinvU, hdgU⟩
    filter_upwards [hU_nhds] with s hs a b
    have h_nbhd_s : ∀ᶠ u in 𝓝 s, g (update4 x p u) * gInv (update4 x p u) = 1 := by
      filter_upwards [hUo.mem_nhds hs] with u hu; exact hinvU u hu
    exact hasDerivAt_matrix_inv_of_mul h_nbhd_s (hdgU s hs) a b
  have h_inv_deriv : ∀ p a b : Fin 4,
      HasDerivAt (fun u => gInv (update4 x p u) a b)
        (dgInvOfDg (gInv x) (dg_fn x) p a b) (x p) := by
    intro p a b
    have h0 := (h_inv_deriv_nbhd p).self_of_nhds a b
    simpa [hup_self_p p] using h0
  have h_dgI_deriv : ∀ p q a b : Fin 4,
      HasDerivAt (fun u => dgInvOfDg (gInv (update4 x p u)) (dg_fn (update4 x p u)) q a b)
        (d2gInvOfD2g (gInv x) (dg_fn x) (d2g_fn x) p q a b) (x p) := by
    intro p q a b
    unfold dgInvOfDg d2gInvOfD2g
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
    have hd_sum : HasDerivAt (fun u => ∑ j : Fin 4, (∑ i : Fin 4,
          gInv (update4 x p u) a i * dg_fn (update4 x p u) q i j) * gInv (update4 x p u) j b)
        (∑ j : Fin 4, ((∑ i : Fin 4, (dgInvOfDg (gInv x) (dg_fn x) p a i * dg_fn x q i j +
          gInv x a i * d2g_fn x p q i j)) * gInv x j b +
          (∑ i : Fin 4, gInv x a i * dg_fn x q i j) * dgInvOfDg (gInv x) (dg_fn x) p j b)) (x p) := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h1 : HasDerivAt (fun u => ∑ i : Fin 4, gInv (update4 x p u) a i * dg_fn (update4 x p u) q i j)
          (∑ i : Fin 4, (dgInvOfDg (gInv x) (dg_fn x) p a i * dg_fn x q i j +
            gInv x a i * d2g_fn x p q i j)) (x p) := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hgI := h_inv_deriv p a i
        have hdg := (hd_dg p).self_of_nhds q i j
        rw [hup_self_p p] at hdg
        refine (hgI.mul hdg).congr_deriv ?_
        rw [hup_self_p p]
      refine (h1.mul (h_inv_deriv p j b)).congr_deriv ?_
      rw [hup_self_p p]
    have hd_neg := hd_sum.neg
    refine hd_neg.congr_deriv ?_
    have hmat :
        (-(dgInvOfDg (gInv x) (dg_fn x) p * dg_fn x q * gInv x +
            gInv x * d2g_fn x p q * gInv x +
            gInv x * dg_fn x q * dgInvOfDg (gInv x) (dg_fn x) p)) a b =
          (-(dgInvOfDg (gInv x) (dg_fn x) q * dg_fn x p * gInv x +
            gInv x * d2g_fn x p q * gInv x +
            gInv x * dg_fn x p * dgInvOfDg (gInv x) (dg_fn x) q)) a b := by
      have hcomm : dgInvOfDg (gInv x) (dg_fn x) p * dg_fn x q * gInv x +
            gInv x * dg_fn x q * dgInvOfDg (gInv x) (dg_fn x) p =
          dgInvOfDg (gInv x) (dg_fn x) q * dg_fn x p * gInv x +
            gInv x * dg_fn x p * dgInvOfDg (gInv x) (dg_fn x) q := by
        unfold dgInvOfDg
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        abel
      rw [add_right_comm (dgInvOfDg (gInv x) (dg_fn x) q * dg_fn x p * gInv x)
            (gInv x * d2g_fn x p q * gInv x) (gInv x * dg_fn x p * dgInvOfDg (gInv x) (dg_fn x) q),
          ← hcomm,
          add_right_comm (dgInvOfDg (gInv x) (dg_fn x) p * dg_fn x q * gInv x)
            (gInv x * dg_fn x q * dgInvOfDg (gInv x) (dg_fn x) p) (gInv x * d2g_fn x p q * gInv x)]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply] at hmat
    rw [← hmat]
    simp only [Finset.sum_mul, Finset.sum_add_distrib, neg_add_rev, ← Finset.sum_neg_distrib]
    congr 1
    have hstep : ∀ j : Fin 4,
        -((∑ i : Fin 4, dgInvOfDg (gInv x) (dg_fn x) p a i * dg_fn x q i j +
            ∑ i : Fin 4, gInv x a i * d2g_fn x p q i j) * gInv x j b) =
          (∑ i : Fin 4, -(gInv x a i * d2g_fn x p q i j * gInv x j b)) +
            ∑ i : Fin 4, -(dgInvOfDg (gInv x) (dg_fn x) p a i * dg_fn x q i j * gInv x j b) :=
      fun j => by simp only [Fin.sum_univ_four]; ring
    rw [Finset.sum_congr rfl fun j _ => hstep j, Finset.sum_add_distrib]
  have h_dgI_deriv_nbhd : ∀ p q : Fin 4, ∀ᶠ s in 𝓝 (x p),
      (∀ a b : Fin 4, HasDerivAt (fun u => dgInvOfDg (gInv (update4 x p u))
          (dg_fn (update4 x p u)) q a b)
        (d2gInvOfD2g (gInv (update4 x p s)) (dg_fn (update4 x p s)) (d2g_fn (update4 x p s)) p q a b) s) := by
    intro p q
    have hU : ∀ᶠ s in 𝓝 (x p),
        (∀ a b : Fin 4, HasDerivAt (fun u => gInv (update4 x p u) a b)
          (dgInvOfDg (gInv (update4 x p s)) (dg_fn (update4 x p s)) p a b) s) ∧
        (∀ q' a b : Fin 4, HasDerivAt (fun u => dg_fn (update4 x p u) q' a b)
          (d2g_fn (update4 x p s) p q' a b) s) :=
      (h_inv_deriv_nbhd p).and (hd_dg p)
    filter_upwards [hU] with s ⟨hinv_s, hdg_s⟩ a b
    unfold dgInvOfDg d2gInvOfD2g
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
    have hd_sum : HasDerivAt (fun u => ∑ j : Fin 4, (∑ i : Fin 4,
          gInv (update4 x p u) a i * dg_fn (update4 x p u) q i j) * gInv (update4 x p u) j b)
        (∑ j : Fin 4, ((∑ i : Fin 4, (dgInvOfDg (gInv (update4 x p s)) (dg_fn (update4 x p s)) p a i *
            dg_fn (update4 x p s) q i j +
            gInv (update4 x p s) a i * d2g_fn (update4 x p s) p q i j)) * gInv (update4 x p s) j b +
          (∑ i : Fin 4, gInv (update4 x p s) a i * dg_fn (update4 x p s) q i j) *
            dgInvOfDg (gInv (update4 x p s)) (dg_fn (update4 x p s)) p j b)) s := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h1 : HasDerivAt (fun u => ∑ i : Fin 4, gInv (update4 x p u) a i * dg_fn (update4 x p u) q i j)
          (∑ i : Fin 4, (dgInvOfDg (gInv (update4 x p s)) (dg_fn (update4 x p s)) p a i *
            dg_fn (update4 x p s) q i j +
            gInv (update4 x p s) a i * d2g_fn (update4 x p s) p q i j)) s :=
        HasDerivAt.fun_sum fun i _ => (hinv_s a i).mul (hdg_s q i j)
      exact h1.mul (hinv_s j b)
    have hd_neg := hd_sum.neg
    refine hd_neg.congr_deriv ?_
    let y := update4 x p s
    have hcomm : dgInvOfDg (gInv y) (dg_fn y) p * dg_fn y q * gInv y +
          gInv y * dg_fn y q * dgInvOfDg (gInv y) (dg_fn y) p =
        dgInvOfDg (gInv y) (dg_fn y) q * dg_fn y p * gInv y +
          gInv y * dg_fn y p * dgInvOfDg (gInv y) (dg_fn y) q := by
      unfold dgInvOfDg
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    have hmat : (-(dgInvOfDg (gInv y) (dg_fn y) p * dg_fn y q * gInv y +
          gInv y * d2g_fn y p q * gInv y +
          gInv y * dg_fn y q * dgInvOfDg (gInv y) (dg_fn y) p)) a b =
        (-(dgInvOfDg (gInv y) (dg_fn y) q * dg_fn y p * gInv y +
          gInv y * d2g_fn y p q * gInv y +
          gInv y * dg_fn y p * dgInvOfDg (gInv y) (dg_fn y) q)) a b := by
      rw [add_right_comm (dgInvOfDg (gInv y) (dg_fn y) q * dg_fn y p * gInv y)
            (gInv y * d2g_fn y p q * gInv y) (gInv y * dg_fn y p * dgInvOfDg (gInv y) (dg_fn y) q),
          ← hcomm,
          add_right_comm (dgInvOfDg (gInv y) (dg_fn y) p * dg_fn y q * gInv y)
            (gInv y * dg_fn y q * dgInvOfDg (gInv y) (dg_fn y) p) (gInv y * d2g_fn y p q * gInv y)]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply] at hmat
    rw [← hmat]
    simp only [Finset.sum_mul, Finset.sum_add_distrib, neg_add_rev, ← Finset.sum_neg_distrib]
    congr 1
    have hstep : ∀ j : Fin 4,
        -((∑ i : Fin 4, dgInvOfDg (gInv y) (dg_fn y) p a i * dg_fn y q i j +
            ∑ i : Fin 4, gInv y a i * d2g_fn y p q i j) * gInv y j b) =
          (∑ i : Fin 4, -(gInv y a i * d2g_fn y p q i j * gInv y j b)) +
            ∑ i : Fin 4, -(dgInvOfDg (gInv y) (dg_fn y) p a i * dg_fn y q i j * gInv y j b) :=
      fun j => by simp only [Fin.sum_univ_four]; ring
    rw [Finset.sum_congr rfl fun j _ => hstep j, Finset.sum_add_distrib]
  have h_kos_deriv : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ lam mu nu : Fin 4,
      HasDerivAt (fun u => koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) lam mu nu)
        (dkoszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)) (d2g_fn (update4 x p s)) p lam mu nu) s := by
    intro p
    filter_upwards [(h_inv_deriv_nbhd p).and (hd_dg p)] with s ⟨hinv_s, hdg_s⟩ lam mu nu
    unfold koszul4 dkoszul4
    refine HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.fun_sum fun rho _ => ?_)
    have ht1 := hinv_s lam rho
    have ht2 := ((hdg_s mu nu rho).add (hdg_s nu mu rho)).sub (hdg_s rho mu nu)
    exact ht1.mul ht2
  have h_dkos_deriv : ∀ p q lam mu nu : Fin 4,
      HasDerivAt (fun u => dkoszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u))
          (d2g_fn (update4 x p u)) q lam mu nu)
        (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x p q lam mu nu) (x p) := by
    intro p q lam mu nu
    unfold dkoszul4 d2koszul4
    refine HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.fun_sum fun rho _ => ?_)
    have hdgI_p := h_inv_deriv p lam rho
    have hdgI_pq := h_dgI_deriv p q lam rho
    have hdg_q := (hd_dg p).self_of_nhds
    rw [hup_self_p p] at hdg_q
    have hdT_p : HasDerivAt (fun u => dg_fn (update4 x p u) mu nu rho +
          dg_fn (update4 x p u) nu mu rho - dg_fn (update4 x p u) rho mu nu)
        (d2g_fn x p mu nu rho + d2g_fn x p nu mu rho - d2g_fn x p rho mu nu) (x p) :=
      ((hdg_q mu nu rho).add (hdg_q nu mu rho)).sub (hdg_q rho mu nu)
    have hdT_pq : HasDerivAt (fun u => d2g_fn (update4 x p u) q mu nu rho +
          d2g_fn (update4 x p u) q nu mu rho - d2g_fn (update4 x p u) q rho mu nu)
        (d3g_x p q mu nu rho + d3g_x p q nu mu rho - d3g_x p q rho mu nu) (x p) :=
      ((hd_d2g p q mu nu rho).add (hd_d2g p q nu mu rho)).sub (hd_d2g p q rho mu nu)
    refine ((hdgI_pq.mul hdT_p).add (hdgI_p.mul hdT_pq)).congr_deriv ?_
    rw [hup_self_p p]
    ring
  have h_kos_at : ∀ p lam mu nu : Fin 4,
      HasDerivAt (fun u => koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) lam mu nu)
        (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p lam mu nu) (x p) := by
    intro p lam mu nu
    have h0 := (h_kos_deriv p).self_of_nhds lam mu nu
    simpa [hup_self_p p] using h0
  have hgsym_x : ∀ l a b : Fin 4, koszul4 (gInv x) (dg_fn x) l a b = koszul4 (gInv x) (dg_fn x) l b a :=
    koszul_sym_23 (gInv x) (hdg_sym x)
  have hdgsym_x : ∀ p l a b : Fin 4, dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p l a b =
      dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p l b a :=
    dkoszul4_sym_34 (gInv x) (hdg_sym x) (hd2g_sym x)
  have hd2gsym_x : ∀ p q l a b : Fin 4,
      d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x p q l a b =
        d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x p q l b a :=
    d2koszul4_sym_45 (gInv x) (hdg_sym x) (hd2g_sym x) hd3g_sym
  have h_ric_deriv : ∀ p mu nu : Fin 4,
      HasDerivAt (fun u =>
        let y := update4 x p u
        ricci4 (koszul4 (gInv y) (dg_fn y)) (dkoszul4 (gInv y) (dg_fn y) (d2g_fn y)) mu nu)
        (dricci4 (koszul4 (gInv x) (dg_fn x)) (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x))
          (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x) p mu nu) (x p) := by
    intro p mu nu
    unfold ricci4
    have hterm : ∀ lam : Fin 4, HasDerivAt (fun u =>
          dkoszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) (d2g_fn (update4 x p u)) lam lam mu nu -
            dkoszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) (d2g_fn (update4 x p u)) nu lam mu lam +
          ∑ sig : Fin 4,
            koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) lam lam sig *
              koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) sig mu nu -
          ∑ sig : Fin 4,
            koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) lam nu sig *
              koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) sig mu lam)
        (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x p lam lam mu nu -
          d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x p nu lam mu lam +
          ∑ sig : Fin 4,
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p lam lam sig * koszul4 (gInv x) (dg_fn x) sig mu nu +
             koszul4 (gInv x) (dg_fn x) lam lam sig * dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p sig mu nu) -
          ∑ sig : Fin 4,
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p lam nu sig * koszul4 (gInv x) (dg_fn x) sig mu lam +
             koszul4 (gInv x) (dg_fn x) lam nu sig * dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p sig mu lam))
        (x p) := fun lam => by
      have ht1 := (h_dkos_deriv p lam lam mu nu).sub (h_dkos_deriv p nu lam mu lam)
      have hs1 : HasDerivAt (fun u => ∑ sig : Fin 4,
            koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) lam lam sig *
              koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) sig mu nu)
          (∑ sig : Fin 4,
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p lam lam sig * koszul4 (gInv x) (dg_fn x) sig mu nu +
             koszul4 (gInv x) (dg_fn x) lam lam sig * dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p sig mu nu)) (x p) :=
        HasDerivAt.fun_sum fun sig _ =>
          ((h_kos_at p lam lam sig).mul (h_kos_at p sig mu nu)).congr_deriv (by rw [hup_self_p p])
      have hs2 : HasDerivAt (fun u => ∑ sig : Fin 4,
            koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) lam nu sig *
              koszul4 (gInv (update4 x p u)) (dg_fn (update4 x p u)) sig mu lam)
          (∑ sig : Fin 4,
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p lam nu sig * koszul4 (gInv x) (dg_fn x) sig mu lam +
             koszul4 (gInv x) (dg_fn x) lam nu sig * dkoszul4 (gInv x) (dg_fn x) (d2g_fn x) p sig mu lam)) (x p) :=
        HasDerivAt.fun_sum fun sig _ =>
          ((h_kos_at p lam nu sig).mul (h_kos_at p sig mu lam)).congr_deriv (by rw [hup_self_p p])
      exact (ht1.add hs1).sub hs2
    refine (HasDerivAt.fun_sum fun lam _ => hterm lam).congr_deriv ?_
    rw [dricci4_eq_sum_dRiemann4 hgsym_x hdgsym_x hd2gsym_x p mu nu]
    refine Finset.sum_congr rfl fun lam _ => ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have h_Rsc_deriv : ∀ p : Fin 4,
      HasDerivAt (fun u =>
        let y := update4 x p u
        ricciScalar4 (gInv y) (ricci4 (koszul4 (gInv y) (dg_fn y)) (dkoszul4 (gInv y) (dg_fn y) (d2g_fn y))))
        (dricciScalar4 (gInv x) (dgInvOfDg (gInv x) (dg_fn x))
          (ricci4 (koszul4 (gInv x) (dg_fn x)) (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x)))
          (dricci4 (koszul4 (gInv x) (dg_fn x)) (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x))
            (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x)) p) (x p) := by
    intro p
    unfold ricciScalar4 dricciScalar4
    exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      ((h_inv_deriv p a b).mul (h_ric_deriv p a b)).congr_deriv (by rw [hup_self_p p])
  refine ⟨fun p mu nu => ?_, fun nu => ?_⟩
  · unfold einstein4 deinstein4
    have h_g_at := (hd_g p).self_of_nhds mu nu
    rw [hup_self_p p] at h_g_at
    have hprod := h_g_at.mul (h_Rsc_deriv p)
    have hsub := ((h_ric_deriv p mu nu).sub (hprod.const_mul (1 / 2 : ℝ))).congr_deriv
      (by rw [hup_self_p p])
    have heq : (fun s =>
        ricci4 (koszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)))
          (dkoszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)) (d2g_fn (update4 x p s))) mu nu -
        (1 / 2 : ℝ) * g (update4 x p s) mu nu *
          ricciScalar4 (gInv (update4 x p s))
            (ricci4 (koszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)))
              (dkoszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)) (d2g_fn (update4 x p s))))) =
      fun s =>
        ricci4 (koszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)))
          (dkoszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)) (d2g_fn (update4 x p s))) mu nu -
        (1 / 2 : ℝ) * (g (update4 x p s) mu nu *
          ricciScalar4 (gInv (update4 x p s))
            (ricci4 (koszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)))
              (dkoszul4 (gInv (update4 x p s)) (dg_fn (update4 x p s)) (d2g_fn (update4 x p s))))) := by
      funext s; ring
    dsimp only
    rw [heq]
    exact hsub
  · exact bianchi_contracted_abstract (hg_sym x) (hgInv_sym x) hx_inv
      (hdg_sym x) (hd2g_sym x) hd2g_comm hd3g_sym hd3g_comm12 hd3g_comm23 nu

/-- Diagonal second partial derivatives `d_p d_q (gSphTD4 e^{2 alpha} e^{2 beta} r theta)`. -/
noncomputable def d2gSphTD4 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => Matrix.diagonal ![-(2 * att + 4 * a_t ^ 2) * e2a, (2 * btt + 4 * bt ^ 2) * e2b, 0, 0]
  | 0, 1 => Matrix.diagonal ![-(2 * atr + 4 * a_t * ar) * e2a, (2 * btr + 4 * bt * br) * e2b, 0, 0]
  | 1, 0 => Matrix.diagonal ![-(2 * atr + 4 * a_t * ar) * e2a, (2 * btr + 4 * bt * br) * e2b, 0, 0]
  | 1, 1 => Matrix.diagonal ![-(2 * arr + 4 * ar ^ 2) * e2a, (2 * brr + 4 * br ^ 2) * e2b, 2, 2 * Real.sin θ ^ 2]
  | 1, 2 => Matrix.diagonal ![0, 0, 0, 4 * r * Real.sin θ * Real.cos θ]
  | 2, 1 => Matrix.diagonal ![0, 0, 0, 4 * r * Real.sin θ * Real.cos θ]
  | 2, 2 => Matrix.diagonal ![0, 0, 0, 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
  | _, _ => 0

private lemma exp2_hasDerivAt {f : ℝ → ℝ} {df0 s0 : ℝ} (h : HasDerivAt f df0 s0) :
    HasDerivAt (fun s => Real.exp (2 * f s)) (2 * df0 * Real.exp (2 * f s0)) s0 := by
  have hf2 : HasDerivAt (fun s => 2 * f s) (2 * df0) s0 := h.const_mul 2
  refine hf2.exp.congr_deriv ?_
  ring

private lemma diagonal_symm (v : Fin 4 → ℝ) (a b : Fin 4) :
    Matrix.diagonal v a b = Matrix.diagonal v b a := by
  by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

private lemma gSphTD4_mul_inv (e2a e2b r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    gSphTD4 e2a e2b r θ * gSphTD4Inv e2a e2b r θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gSphTD4, gSphTD4Inv, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, Matrix.one_apply] <;>
    (simp; try field_simp [ha, hb, hr, hs])

private lemma dgInv_gSphTD4_eq (e2a e2b a_t ar bt br r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    dgInvOfDg (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ) =
      fun q =>
        match q with
        | 0 => Matrix.diagonal ![2 * a_t / e2a, -(2 * bt / e2b), 0, 0]
        | 1 => Matrix.diagonal ![2 * ar / e2a, -(2 * br / e2b), -(2 / r ^ 3), -(2 / (r ^ 3 * Real.sin θ ^ 2))]
        | 2 => Matrix.diagonal ![0, 0, 0, -(2 * Real.cos θ / (r ^ 2 * Real.sin θ ^ 3))]
        | 3 => 0 := by
  ext q i j
  fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp [dgInvOfDg, gSphTD4Inv, dgSphTD4] <;>
    (try field_simp [ha, hb, hr, hs])

private lemma koszul4_gSphTD4_eq (e2a e2b a_t ar bt br r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    koszul4 (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ) =
      gammaSphTD4 e2a e2b a_t ar bt br r θ := by
  ext lam mu nu
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [koszul4, Fin.sum_univ_four, gSphTD4Inv, dgSphTD4, gammaSphTD4] <;>
    (try field_simp [ha, hb, hr, hs])

set_option maxHeartbeats 800000 in
private lemma dkoszul4_gSphTD4_q0 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) (lam mu nu : Fin 4) :
    dkoszul4 (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ)
      (d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 lam mu nu =
      dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 0 lam mu nu := by
  unfold dkoszul4
  rw [dgInv_gSphTD4_eq e2a e2b a_t ar bt br r θ ha hb hr hs]
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [Fin.sum_univ_four, gSphTD4Inv, dgSphTD4, d2gSphTD4, dgammaSphTD4] <;>
    (try field_simp [ha, hb, hr, hs]) <;>
    (try ring)

set_option maxHeartbeats 800000 in
private lemma dkoszul4_gSphTD4_q1 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) (lam mu nu : Fin 4) :
    dkoszul4 (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ)
      (d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 1 lam mu nu =
      dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 1 lam mu nu := by
  unfold dkoszul4
  rw [dgInv_gSphTD4_eq e2a e2b a_t ar bt br r θ ha hb hr hs]
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [Fin.sum_univ_four, gSphTD4Inv, dgSphTD4, d2gSphTD4, dgammaSphTD4] <;>
    (try field_simp [ha, hb, hr, hs]) <;>
    (try ring)

set_option maxHeartbeats 800000 in
private lemma dkoszul4_gSphTD4_q2 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) (lam mu nu : Fin 4) :
    dkoszul4 (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ)
      (d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 2 lam mu nu =
      dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 2 lam mu nu := by
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  unfold dkoszul4
  rw [dgInv_gSphTD4_eq e2a e2b a_t ar bt br r θ ha hb hr hs]
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [Fin.sum_univ_four, gSphTD4Inv, dgSphTD4, d2gSphTD4, dgammaSphTD4] <;>
    (try field_simp [ha, hb, hr, hs]) <;>
    (try rw [hcos]) <;>
    (try ring)

private lemma dkoszul4_gSphTD4_q3 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) (lam mu nu : Fin 4) :
    dkoszul4 (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ)
      (d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 3 lam mu nu =
      dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 3 lam mu nu := by
  unfold dkoszul4
  rw [dgInv_gSphTD4_eq e2a e2b a_t ar bt br r θ ha hb hr hs]
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [gSphTD4Inv, dgSphTD4, d2gSphTD4, dgammaSphTD4]

private lemma dkoszul4_gSphTD4_eq (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    dkoszul4 (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ)
      (d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) =
      dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ := by
  ext q lam mu nu
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · exact dkoszul4_gSphTD4_q0 e2a e2b a_t ar bt br att atr arr btt btr brr r θ ha hb hr hs lam mu nu
  · exact dkoszul4_gSphTD4_q1 e2a e2b a_t ar bt br att atr arr btt btr brr r θ ha hb hr hs lam mu nu
  · exact dkoszul4_gSphTD4_q2 e2a e2b a_t ar bt br att atr arr btt btr brr r θ ha hb hr hs lam mu nu
  · exact dkoszul4_gSphTD4_q3 e2a e2b a_t ar bt br att atr arr btt btr brr r θ ha hb hr hs lam mu nu

private noncomputable def d3gSphTD4
    (e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ : ℝ) :
    Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0, 0 => Matrix.diagonal ![-(2 * attt + 12 * a_t * att + 8 * a_t ^ 3) * e2a,
      (2 * bttt + 12 * bt * btt + 8 * bt ^ 3) * e2b, 0, 0]
  | 0, 0, 1 => Matrix.diagonal ![-(2 * attr + 8 * a_t * atr + 4 * ar * att + 8 * a_t ^ 2 * ar) * e2a,
      (2 * bttr + 8 * bt * btr + 4 * br * btt + 8 * bt ^ 2 * br) * e2b, 0, 0]
  | 0, 1, 0 => Matrix.diagonal ![-(2 * attr + 8 * a_t * atr + 4 * ar * att + 8 * a_t ^ 2 * ar) * e2a,
      (2 * bttr + 8 * bt * btr + 4 * br * btt + 8 * bt ^ 2 * br) * e2b, 0, 0]
  | 1, 0, 0 => Matrix.diagonal ![-(2 * attr + 8 * a_t * atr + 4 * ar * att + 8 * a_t ^ 2 * ar) * e2a,
      (2 * bttr + 8 * bt * btr + 4 * br * btt + 8 * bt ^ 2 * br) * e2b, 0, 0]
  | 0, 1, 1 => Matrix.diagonal ![-(2 * atrr + 8 * ar * atr + 4 * a_t * arr + 8 * a_t * ar ^ 2) * e2a,
      (2 * btrr + 8 * br * btr + 4 * bt * brr + 8 * bt * br ^ 2) * e2b, 0, 0]
  | 1, 0, 1 => Matrix.diagonal ![-(2 * atrr + 8 * ar * atr + 4 * a_t * arr + 8 * a_t * ar ^ 2) * e2a,
      (2 * btrr + 8 * br * btr + 4 * bt * brr + 8 * bt * br ^ 2) * e2b, 0, 0]
  | 1, 1, 0 => Matrix.diagonal ![-(2 * atrr + 8 * ar * atr + 4 * a_t * arr + 8 * a_t * ar ^ 2) * e2a,
      (2 * btrr + 8 * br * btr + 4 * bt * brr + 8 * bt * br ^ 2) * e2b, 0, 0]
  | 1, 1, 1 => Matrix.diagonal ![-(2 * arrr + 12 * ar * arr + 8 * ar ^ 3) * e2a,
      (2 * brrr + 12 * br * brr + 8 * br ^ 3) * e2b, 0, 0]
  | 1, 1, 2 => Matrix.diagonal ![0, 0, 0, 4 * Real.sin θ * Real.cos θ]
  | 1, 2, 1 => Matrix.diagonal ![0, 0, 0, 4 * Real.sin θ * Real.cos θ]
  | 2, 1, 1 => Matrix.diagonal ![0, 0, 0, 4 * Real.sin θ * Real.cos θ]
  | 1, 2, 2 => Matrix.diagonal ![0, 0, 0, 4 * rv * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
  | 2, 1, 2 => Matrix.diagonal ![0, 0, 0, 4 * rv * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
  | 2, 2, 1 => Matrix.diagonal ![0, 0, 0, 4 * rv * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
  | 2, 2, 2 => Matrix.diagonal ![0, 0, 0, -(8 * rv ^ 2 * Real.sin θ * Real.cos θ)]
  | _, _, _ => 0

private lemma dgSphTD4_sym (e2a e2b a_t ar bt br r θ : ℝ) (q a b : Fin 4) :
    dgSphTD4 e2a e2b a_t ar bt br r θ q a b = dgSphTD4 e2a e2b a_t ar bt br r θ q b a := by
  fin_cases q <;> first | exact diagonal_symm _ a b | rfl

private lemma d2gSphTD4_sym (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) (q r' a b : Fin 4) :
    d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ q r' a b =
      d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ q r' b a := by
  fin_cases q <;> fin_cases r' <;> first | exact diagonal_symm _ a b | rfl

private lemma d2gSphTD4_comm (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) (q r' a b : Fin 4) :
    d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ q r' a b =
      d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ r' q a b := by
  fin_cases q <;> fin_cases r' <;> rfl

private lemma d3gSphTD4_sym
    (e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ : ℝ)
    (p q r' a b : Fin 4) :
    d3gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ p q r' a b =
      d3gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ p q r' b a := by
  fin_cases p <;> fin_cases q <;> fin_cases r' <;> first | exact diagonal_symm _ a b | rfl

private lemma d3gSphTD4_comm12
    (e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ : ℝ)
    (p q r' a b : Fin 4) :
    d3gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ p q r' a b =
      d3gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ q p r' a b := by
  fin_cases p <;> fin_cases q <;> fin_cases r' <;> rfl

private lemma d3gSphTD4_comm23
    (e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ : ℝ)
    (p q r' a b : Fin 4) :
    d3gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ p q r' a b =
      d3gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr attt attr atrr arrr bttt bttr btrr brrr rv θ p r' q a b := by
  fin_cases p <;> fin_cases q <;> fin_cases r' <;> rfl

private lemma d2gSphTD4_hasDerivAt_p0
    (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr : ℝ → ℝ → ℝ)
    (x : Fin 4 → ℝ)
    (h1_t : HasDerivAt (fun s => α s (x 1)) (α_t (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => β s (x 1)) (β_t (x 0) (x 1)) (x 0))
    (h2_t : HasDerivAt (fun s => α_t s (x 1)) (α_tt (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => α_r s (x 1)) (α_tr (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => β_t s (x 1)) (β_tt (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => β_r s (x 1)) (β_tr (x 0) (x 1)) (x 0))
    (h3_t : HasDerivAt (fun s => α_tt s (x 1)) (α_ttt (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => α_tr s (x 1)) (α_ttr (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => α_rr s (x 1)) (α_trr (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => β_tt s (x 1)) (β_ttt (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => β_tr s (x 1)) (β_ttr (x 0) (x 1)) (x 0) ∧
      HasDerivAt (fun s => β_rr s (x 1)) (β_trr (x 0) (x 1)) (x 0))
    (q r' a b : Fin 4) :
    HasDerivAt (fun u =>
        let y := update4 x 0 u
        d2gSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
          (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1))
          (α_tt (y 0) (y 1)) (α_tr (y 0) (y 1)) (α_rr (y 0) (y 1))
          (β_tt (y 0) (y 1)) (β_tr (y 0) (y 1)) (β_rr (y 0) (y 1)) (y 1) (y 2) q r' a b)
      (d3gSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
        (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1))
        (α_tt (x 0) (x 1)) (α_tr (x 0) (x 1)) (α_rr (x 0) (x 1))
        (β_tt (x 0) (x 1)) (β_tr (x 0) (x 1)) (β_rr (x 0) (x 1))
        (α_ttt (x 0) (x 1)) (α_ttr (x 0) (x 1)) (α_trr (x 0) (x 1)) (α_rrr (x 0) (x 1))
        (β_ttt (x 0) (x 1)) (β_ttr (x 0) (x 1)) (β_trr (x 0) (x 1)) (β_rrr (x 0) (x 1))
        (x 1) (x 2) 0 q r' a b) (x 0) := by
  by_cases hab : a = b
  · subst hab
    have ha : HasDerivAt (fun u => Real.exp (2 * α u (x 1)))
        (2 * α_t (x 0) (x 1) * Real.exp (2 * α (x 0) (x 1))) (x 0) := exp2_hasDerivAt h1_t.1
    have hb : HasDerivAt (fun u => Real.exp (2 * β u (x 1)))
        (2 * β_t (x 0) (x 1) * Real.exp (2 * β (x 0) (x 1))) (x 0) := exp2_hasDerivAt h1_t.2
    have ht00a0 : HasDerivAt (fun u => -(2 * α_tt u (x 1) + 4 * α_t u (x 1) ^ 2) *
        Real.exp (2 * α u (x 1)))
        ((-(8 * α_t (x 0) (x 1) ^ 3 + 12 * α_t (x 0) (x 1) * α_tt (x 0) (x 1) +
          2 * α_ttt (x 0) (x 1))) * Real.exp (2 * α (x 0) (x 1))) (x 0) := by
      refine (((h3_t.1.const_mul 2).add ((h2_t.1.fun_pow 2).const_mul 4)).neg.mul ha).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply]; ring
    have ht00a : HasDerivAt (fun u => (-(4 * α_t u (x 1) ^ 2) + -(2 * α_tt u (x 1))) *
        Real.exp (2 * α u (x 1)))
        ((-(8 * α_t (x 0) (x 1) ^ 3 + 12 * α_t (x 0) (x 1) * α_tt (x 0) (x 1) +
          2 * α_ttt (x 0) (x 1))) * Real.exp (2 * α (x 0) (x 1))) (x 0) :=
      ht00a0.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp; ring)
    have ht00b : HasDerivAt (fun u => (2 * β_tt u (x 1) + 4 * β_t u (x 1) ^ 2) *
        Real.exp (2 * β u (x 1)))
        ((2 * β_ttt (x 0) (x 1) + 12 * β_t (x 0) (x 1) * β_tt (x 0) (x 1) +
          8 * β_t (x 0) (x 1) ^ 3) * Real.exp (2 * β (x 0) (x 1))) (x 0) := by
      refine (((h3_t.2.2.2.1.const_mul 2).add ((h2_t.2.2.1.fun_pow 2).const_mul 4)).mul hb).congr_deriv ?_
      simp only [Pi.add_apply]; ring
    have ht01a0 : HasDerivAt (fun u => -(2 * α_tr u (x 1) + 4 * (α_t u (x 1) * α_r u (x 1))) *
        Real.exp (2 * α u (x 1)))
        ((-(8 * α_t (x 0) (x 1) ^ 2 * α_r (x 0) (x 1) + 4 * α_r (x 0) (x 1) * α_tt (x 0) (x 1) +
          8 * α_t (x 0) (x 1) * α_tr (x 0) (x 1) + 2 * α_ttr (x 0) (x 1))) *
          Real.exp (2 * α (x 0) (x 1))) (x 0) := by
      refine (((h3_t.2.1.const_mul 2).add ((h2_t.1.mul h2_t.2.1).const_mul 4)).neg.mul ha).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]; ring
    have ht01a : HasDerivAt (fun u => (-(4 * α_t u (x 1) * α_r u (x 1)) + -(2 * α_tr u (x 1))) *
        Real.exp (2 * α u (x 1)))
        ((-(8 * α_t (x 0) (x 1) ^ 2 * α_r (x 0) (x 1) + 4 * α_r (x 0) (x 1) * α_tt (x 0) (x 1) +
          8 * α_t (x 0) (x 1) * α_tr (x 0) (x 1) + 2 * α_ttr (x 0) (x 1))) *
          Real.exp (2 * α (x 0) (x 1))) (x 0) :=
      ht01a0.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp; ring)
    have ht01b : HasDerivAt (fun u => (2 * β_tr u (x 1) + 4 * β_t u (x 1) * β_r u (x 1)) *
        Real.exp (2 * β u (x 1)))
        ((2 * β_ttr (x 0) (x 1) + 8 * β_t (x 0) (x 1) * β_tr (x 0) (x 1) +
          4 * β_r (x 0) (x 1) * β_tt (x 0) (x 1) + 8 * β_t (x 0) (x 1) ^ 2 * β_r (x 0) (x 1)) *
          Real.exp (2 * β (x 0) (x 1))) (x 0) := by
      have ht01b0 := (((h3_t.2.2.2.2.1.const_mul 2).add ((h2_t.2.2.1.mul h2_t.2.2.2).const_mul 4)).mul hb)
      refine (ht01b0.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        simp only [Pi.mul_apply, Pi.add_apply]; ring)).congr_deriv ?_
      simp only [Pi.add_apply, Pi.mul_apply]; ring
    have ht11a0 : HasDerivAt (fun u => -(2 * α_rr u (x 1) + 4 * α_r u (x 1) ^ 2) *
        Real.exp (2 * α u (x 1)))
        ((-(8 * α_t (x 0) (x 1) * α_r (x 0) (x 1) ^ 2 + 4 * α_t (x 0) (x 1) * α_rr (x 0) (x 1) +
          8 * α_r (x 0) (x 1) * α_tr (x 0) (x 1) + 2 * α_trr (x 0) (x 1))) *
          Real.exp (2 * α (x 0) (x 1))) (x 0) := by
      refine (((h3_t.2.2.1.const_mul 2).add ((h2_t.2.1.fun_pow 2).const_mul 4)).neg.mul ha).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply]; ring
    have ht11a : HasDerivAt (fun u => (-(4 * α_r u (x 1) ^ 2) + -(2 * α_rr u (x 1))) *
        Real.exp (2 * α u (x 1)))
        ((-(8 * α_t (x 0) (x 1) * α_r (x 0) (x 1) ^ 2 + 4 * α_t (x 0) (x 1) * α_rr (x 0) (x 1) +
          8 * α_r (x 0) (x 1) * α_tr (x 0) (x 1) + 2 * α_trr (x 0) (x 1))) *
          Real.exp (2 * α (x 0) (x 1))) (x 0) :=
      ht11a0.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp; ring)
    have ht11b : HasDerivAt (fun u => (2 * β_rr u (x 1) + 4 * β_r u (x 1) ^ 2) *
        Real.exp (2 * β u (x 1)))
        ((2 * β_trr (x 0) (x 1) + 8 * β_r (x 0) (x 1) * β_tr (x 0) (x 1) +
          4 * β_t (x 0) (x 1) * β_rr (x 0) (x 1) + 8 * β_t (x 0) (x 1) * β_r (x 0) (x 1) ^ 2) *
          Real.exp (2 * β (x 0) (x 1))) (x 0) := by
      refine (((h3_t.2.2.2.2.2.const_mul 2).add ((h2_t.2.2.2.fun_pow 2).const_mul 4)).mul hb).congr_deriv ?_
      simp only [Pi.add_apply]; ring
    fin_cases q <;> fin_cases r' <;> fin_cases a <;>
      simp [d2gSphTD4, d3gSphTD4, update4] <;>
      first
        | exact hasDerivAt_const _ _
        | (refine ht00a.congr_deriv ?_; ring)
        | (refine ht00b.congr_deriv ?_; ring)
        | (refine ht01a.congr_deriv ?_; ring)
        | (refine ht01b.congr_deriv ?_; ring)
        | (refine ht11a.congr_deriv ?_; ring)
        | (refine ht11b.congr_deriv ?_; ring)
  · fin_cases q <;> fin_cases r' <;>
      simp [d2gSphTD4, d3gSphTD4, update4, hab] <;>
      exact hasDerivAt_const _ _

private lemma d2gSphTD4_hasDerivAt_p1
    (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr : ℝ → ℝ → ℝ)
    (x : Fin 4 → ℝ)
    (h1_r : HasDerivAt (fun ρ => α (x 0) ρ) (α_r (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => β (x 0) ρ) (β_r (x 0) (x 1)) (x 1))
    (h2_r : HasDerivAt (fun ρ => α_t (x 0) ρ) (α_tr (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => α_r (x 0) ρ) (α_rr (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => β_t (x 0) ρ) (β_tr (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => β_r (x 0) ρ) (β_rr (x 0) (x 1)) (x 1))
    (h3_r : HasDerivAt (fun ρ => α_tt (x 0) ρ) (α_ttr (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => α_tr (x 0) ρ) (α_trr (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => α_rr (x 0) ρ) (α_rrr (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => β_tt (x 0) ρ) (β_ttr (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => β_tr (x 0) ρ) (β_trr (x 0) (x 1)) (x 1) ∧
      HasDerivAt (fun ρ => β_rr (x 0) ρ) (β_rrr (x 0) (x 1)) (x 1))
    (q r' a b : Fin 4) :
    HasDerivAt (fun u =>
        let y := update4 x 1 u
        d2gSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
          (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1))
          (α_tt (y 0) (y 1)) (α_tr (y 0) (y 1)) (α_rr (y 0) (y 1))
          (β_tt (y 0) (y 1)) (β_tr (y 0) (y 1)) (β_rr (y 0) (y 1)) (y 1) (y 2) q r' a b)
      (d3gSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
        (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1))
        (α_tt (x 0) (x 1)) (α_tr (x 0) (x 1)) (α_rr (x 0) (x 1))
        (β_tt (x 0) (x 1)) (β_tr (x 0) (x 1)) (β_rr (x 0) (x 1))
        (α_ttt (x 0) (x 1)) (α_ttr (x 0) (x 1)) (α_trr (x 0) (x 1)) (α_rrr (x 0) (x 1))
        (β_ttt (x 0) (x 1)) (β_ttr (x 0) (x 1)) (β_trr (x 0) (x 1)) (β_rrr (x 0) (x 1))
        (x 1) (x 2) 1 q r' a b) (x 1) := by
  by_cases hab : a = b
  · subst hab
    have ha : HasDerivAt (fun u => Real.exp (2 * α (x 0) u))
        (2 * α_r (x 0) (x 1) * Real.exp (2 * α (x 0) (x 1))) (x 1) := exp2_hasDerivAt h1_r.1
    have hb : HasDerivAt (fun u => Real.exp (2 * β (x 0) u))
        (2 * β_r (x 0) (x 1) * Real.exp (2 * β (x 0) (x 1))) (x 1) := exp2_hasDerivAt h1_r.2
    have hr00a0 : HasDerivAt (fun u => -(2 * α_tt (x 0) u + 4 * α_t (x 0) u ^ 2) *
        Real.exp (2 * α (x 0) u))
        ((-(8 * α_t (x 0) (x 1) ^ 2 * α_r (x 0) (x 1) + 4 * α_r (x 0) (x 1) * α_tt (x 0) (x 1) +
          8 * α_t (x 0) (x 1) * α_tr (x 0) (x 1) + 2 * α_ttr (x 0) (x 1))) *
          Real.exp (2 * α (x 0) (x 1))) (x 1) := by
      refine (((h3_r.1.const_mul 2).add ((h2_r.1.fun_pow 2).const_mul 4)).neg.mul ha).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply]; ring
    have hr00a : HasDerivAt (fun u => (-(4 * α_t (x 0) u ^ 2) + -(2 * α_tt (x 0) u)) *
        Real.exp (2 * α (x 0) u))
        ((-(8 * α_t (x 0) (x 1) ^ 2 * α_r (x 0) (x 1) + 4 * α_r (x 0) (x 1) * α_tt (x 0) (x 1) +
          8 * α_t (x 0) (x 1) * α_tr (x 0) (x 1) + 2 * α_ttr (x 0) (x 1))) *
          Real.exp (2 * α (x 0) (x 1))) (x 1) :=
      hr00a0.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp; ring)
    have hr00b : HasDerivAt (fun u => (2 * β_tt (x 0) u + 4 * β_t (x 0) u ^ 2) *
        Real.exp (2 * β (x 0) u))
        ((2 * β_ttr (x 0) (x 1) + 8 * β_t (x 0) (x 1) * β_tr (x 0) (x 1) +
          4 * β_r (x 0) (x 1) * β_tt (x 0) (x 1) + 8 * β_t (x 0) (x 1) ^ 2 * β_r (x 0) (x 1)) *
          Real.exp (2 * β (x 0) (x 1))) (x 1) := by
      refine (((h3_r.2.2.2.1.const_mul 2).add ((h2_r.2.2.1.fun_pow 2).const_mul 4)).mul hb).congr_deriv ?_
      simp only [Pi.add_apply]; ring
    have hr01a0 : HasDerivAt (fun u => -(2 * α_tr (x 0) u + 4 * (α_t (x 0) u * α_r (x 0) u)) *
        Real.exp (2 * α (x 0) u))
        ((-(8 * α_t (x 0) (x 1) * α_r (x 0) (x 1) ^ 2 + 4 * α_t (x 0) (x 1) * α_rr (x 0) (x 1) +
          8 * α_r (x 0) (x 1) * α_tr (x 0) (x 1) + 2 * α_trr (x 0) (x 1))) *
          Real.exp (2 * α (x 0) (x 1))) (x 1) := by
      refine (((h3_r.2.1.const_mul 2).add ((h2_r.1.mul h2_r.2.1).const_mul 4)).neg.mul ha).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]; ring
    have hr01a : HasDerivAt (fun u => (-(4 * α_t (x 0) u * α_r (x 0) u) + -(2 * α_tr (x 0) u)) *
        Real.exp (2 * α (x 0) u))
        ((-(8 * α_t (x 0) (x 1) * α_r (x 0) (x 1) ^ 2 + 4 * α_t (x 0) (x 1) * α_rr (x 0) (x 1) +
          8 * α_r (x 0) (x 1) * α_tr (x 0) (x 1) + 2 * α_trr (x 0) (x 1))) *
          Real.exp (2 * α (x 0) (x 1))) (x 1) :=
      hr01a0.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp; ring)
    have hr01b : HasDerivAt (fun u => (2 * β_tr (x 0) u + 4 * β_t (x 0) u * β_r (x 0) u) *
        Real.exp (2 * β (x 0) u))
        ((2 * β_trr (x 0) (x 1) + 8 * β_r (x 0) (x 1) * β_tr (x 0) (x 1) +
          4 * β_t (x 0) (x 1) * β_rr (x 0) (x 1) + 8 * β_t (x 0) (x 1) * β_r (x 0) (x 1) ^ 2) *
          Real.exp (2 * β (x 0) (x 1))) (x 1) := by
      have hr01b0 := (((h3_r.2.2.2.2.1.const_mul 2).add ((h2_r.2.2.1.mul h2_r.2.2.2).const_mul 4)).mul hb)
      refine (hr01b0.congr_of_eventuallyEq (Eventually.of_forall fun u => by
        simp only [Pi.mul_apply, Pi.add_apply]; ring)).congr_deriv ?_
      simp only [Pi.add_apply, Pi.mul_apply]; ring
    have hr11a0 : HasDerivAt (fun u => -(2 * α_rr (x 0) u + 4 * α_r (x 0) u ^ 2) *
        Real.exp (2 * α (x 0) u))
        ((-(8 * α_r (x 0) (x 1) ^ 3 + 12 * α_r (x 0) (x 1) * α_rr (x 0) (x 1) +
          2 * α_rrr (x 0) (x 1))) * Real.exp (2 * α (x 0) (x 1))) (x 1) := by
      refine (((h3_r.2.2.1.const_mul 2).add ((h2_r.2.1.fun_pow 2).const_mul 4)).neg.mul ha).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply]; ring
    have hr11a : HasDerivAt (fun u => (-(4 * α_r (x 0) u ^ 2) + -(2 * α_rr (x 0) u)) *
        Real.exp (2 * α (x 0) u))
        ((-(8 * α_r (x 0) (x 1) ^ 3 + 12 * α_r (x 0) (x 1) * α_rr (x 0) (x 1) +
          2 * α_rrr (x 0) (x 1))) * Real.exp (2 * α (x 0) (x 1))) (x 1) :=
      hr11a0.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp; ring)
    have hr11b : HasDerivAt (fun u => (2 * β_rr (x 0) u + 4 * β_r (x 0) u ^ 2) *
        Real.exp (2 * β (x 0) u))
        ((2 * β_rrr (x 0) (x 1) + 12 * β_r (x 0) (x 1) * β_rr (x 0) (x 1) +
          8 * β_r (x 0) (x 1) ^ 3) * Real.exp (2 * β (x 0) (x 1))) (x 1) := by
      refine (((h3_r.2.2.2.2.2.const_mul 2).add ((h2_r.2.2.2.fun_pow 2).const_mul 4)).mul hb).congr_deriv ?_
      simp only [Pi.add_apply]; ring
    have hr12 : HasDerivAt (fun u : ℝ => 4 * u * Real.sin (x 2) * Real.cos (x 2))
        (4 * Real.sin (x 2) * Real.cos (x 2)) (x 1) := by
      refine ((((hasDerivAt_id' (x 1)).const_mul 4).mul_const (Real.sin (x 2))).mul_const
        (Real.cos (x 2))).congr_deriv ?_; ring
    have hr22 : HasDerivAt (fun u : ℝ => 2 * u ^ 2 * (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2))
        (4 * x 1 * (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 1) := by
      refine ((((hasDerivAt_id' (x 1)).fun_pow 2).const_mul 2).mul_const
        (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
    fin_cases q <;> fin_cases r' <;> fin_cases a <;>
      simp [d2gSphTD4, d3gSphTD4, update4] <;>
      first
        | exact hasDerivAt_const _ _
        | (refine hr00a.congr_deriv ?_; ring)
        | (refine hr00b.congr_deriv ?_; ring)
        | (refine hr01a.congr_deriv ?_; ring)
        | (refine hr01b.congr_deriv ?_; ring)
        | (refine hr11a.congr_deriv ?_; ring)
        | (refine hr11b.congr_deriv ?_; ring)
        | exact hr12
        | exact hr22
  · fin_cases q <;> fin_cases r' <;>
      simp [d2gSphTD4, d3gSphTD4, update4, hab] <;>
      exact hasDerivAt_const _ _

private lemma d2gSphTD4_hasDerivAt_p2
    (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr : ℝ → ℝ → ℝ)
    (x : Fin 4 → ℝ) (q r' a b : Fin 4) :
    HasDerivAt (fun u =>
        let y := update4 x 2 u
        d2gSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
          (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1))
          (α_tt (y 0) (y 1)) (α_tr (y 0) (y 1)) (α_rr (y 0) (y 1))
          (β_tt (y 0) (y 1)) (β_tr (y 0) (y 1)) (β_rr (y 0) (y 1)) (y 1) (y 2) q r' a b)
      (d3gSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
        (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1))
        (α_tt (x 0) (x 1)) (α_tr (x 0) (x 1)) (α_rr (x 0) (x 1))
        (β_tt (x 0) (x 1)) (β_tr (x 0) (x 1)) (β_rr (x 0) (x 1))
        (α_ttt (x 0) (x 1)) (α_ttr (x 0) (x 1)) (α_trr (x 0) (x 1)) (α_rrr (x 0) (x 1))
        (β_ttt (x 0) (x 1)) (β_ttr (x 0) (x 1)) (β_trr (x 0) (x 1)) (β_rrr (x 0) (x 1))
        (x 1) (x 2) 2 q r' a b) (x 2) := by
  by_cases hab : a = b
  · subst hab
    have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
      refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_; ring
    have ht_11 : HasDerivAt (fun θ => 2 * Real.sin θ ^ 2)
        (4 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
      refine (hs2.const_mul 2).congr_deriv ?_; ring
    have ht_12 : HasDerivAt (fun θ => 4 * x 1 * Real.sin θ * Real.cos θ)
        (4 * x 1 * (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 2) := by
      have heq : (fun θ => 4 * x 1 * Real.sin θ * Real.cos θ) =
          fun θ => (4 * x 1) * (Real.sin θ * Real.cos θ) := by ext θ; ring
      have hsc : HasDerivAt (fun θ => Real.sin θ * Real.cos θ)
          (Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) (x 2) := by
        refine ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).congr_deriv ?_; ring
      rw [heq]
      refine (hsc.const_mul (4 * x 1)).congr_deriv ?_; ring
    have ht_22 : HasDerivAt (fun θ => 2 * x 1 ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2))
        (-(8 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2))) (x 2) := by
      have hc2 := (Real.hasDerivAt_cos (x 2)).fun_pow 2
      have hs2' := (Real.hasDerivAt_sin (x 2)).fun_pow 2
      refine ((hc2.sub hs2').const_mul (2 * x 1 ^ 2)).congr_deriv ?_; ring
    fin_cases q <;> fin_cases r' <;> fin_cases a <;>
      simp [d2gSphTD4, d3gSphTD4, update4] <;>
      first
        | exact hasDerivAt_const _ _
        | exact ht_11
        | exact ht_12
        | exact ht_22
  · fin_cases q <;> fin_cases r' <;>
      simp [d2gSphTD4, d3gSphTD4, update4, hab] <;>
      exact hasDerivAt_const _ _

private lemma d2gSphTD4_hasDerivAt_p3
    (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr : ℝ → ℝ → ℝ)
    (x : Fin 4 → ℝ) (q r' a b : Fin 4) :
    HasDerivAt (fun u =>
        let y := update4 x 3 u
        d2gSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
          (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1))
          (α_tt (y 0) (y 1)) (α_tr (y 0) (y 1)) (α_rr (y 0) (y 1))
          (β_tt (y 0) (y 1)) (β_tr (y 0) (y 1)) (β_rr (y 0) (y 1)) (y 1) (y 2) q r' a b)
      (d3gSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
        (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1))
        (α_tt (x 0) (x 1)) (α_tr (x 0) (x 1)) (α_rr (x 0) (x 1))
        (β_tt (x 0) (x 1)) (β_tr (x 0) (x 1)) (β_rr (x 0) (x 1))
        (α_ttt (x 0) (x 1)) (α_ttr (x 0) (x 1)) (α_trr (x 0) (x 1)) (α_rrr (x 0) (x 1))
        (β_ttt (x 0) (x 1)) (β_ttr (x 0) (x 1)) (β_trr (x 0) (x 1)) (β_rrr (x 0) (x 1))
        (x 1) (x 2) 3 q r' a b) (x 3) := by
  fin_cases q <;> fin_cases r' <;>
    simp [d2gSphTD4, d3gSphTD4, update4] <;>
    exact hasDerivAt_const _ _

set_option maxHeartbeats 400000 in
private lemma bianchi_gSphTD4_hasDerivAt
    (r0 : ℝ) (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr
      α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr : ℝ → ℝ → ℝ)
    (x : Fin 4 → ℝ) (hr0 : 0 ≤ r0) (hx1 : r0 < x 1) (hs : Real.sin (x 2) ≠ 0)
    (h1_t : ∀ t r : ℝ, r0 < r →
      HasDerivAt (fun s => α s r) (α_t t r) t ∧ HasDerivAt (fun s => β s r) (β_t t r) t)
    (h1_r : ∀ t r : ℝ, r0 < r →
      HasDerivAt (fun ρ => α t ρ) (α_r t r) r ∧ HasDerivAt (fun ρ => β t ρ) (β_r t r) r)
    (h2_t : ∀ t r : ℝ, r0 < r →
      HasDerivAt (fun s => α_t s r) (α_tt t r) t ∧
      HasDerivAt (fun s => α_r s r) (α_tr t r) t ∧
      HasDerivAt (fun s => β_t s r) (β_tt t r) t ∧
      HasDerivAt (fun s => β_r s r) (β_tr t r) t)
    (h2_r : ∀ t r : ℝ, r0 < r →
      HasDerivAt (fun ρ => α_t t ρ) (α_tr t r) r ∧
      HasDerivAt (fun ρ => α_r t ρ) (α_rr t r) r ∧
      HasDerivAt (fun ρ => β_t t ρ) (β_tr t r) r ∧
      HasDerivAt (fun ρ => β_r t ρ) (β_rr t r) r)
    (h3_t : ∀ t r : ℝ, r0 < r →
      HasDerivAt (fun s => α_tt s r) (α_ttt t r) t ∧
      HasDerivAt (fun s => α_tr s r) (α_ttr t r) t ∧
      HasDerivAt (fun s => α_rr s r) (α_trr t r) t ∧
      HasDerivAt (fun s => β_tt s r) (β_ttt t r) t ∧
      HasDerivAt (fun s => β_tr s r) (β_ttr t r) t ∧
      HasDerivAt (fun s => β_rr s r) (β_trr t r) t)
    (h3_r : ∀ t r : ℝ, r0 < r →
      HasDerivAt (fun ρ => α_tt t ρ) (α_ttr t r) r ∧
      HasDerivAt (fun ρ => α_tr t ρ) (α_trr t r) r ∧
      HasDerivAt (fun ρ => α_rr t ρ) (α_rrr t r) r ∧
      HasDerivAt (fun ρ => β_tt t ρ) (β_ttr t r) r ∧
      HasDerivAt (fun ρ => β_tr t ρ) (β_trr t r) r ∧
      HasDerivAt (fun ρ => β_rr t ρ) (β_rrr t r) r) :
    let g_fn : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
      gSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1))) (y 1) (y 2)
    let gInv_fn : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
      gSphTD4Inv (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1))) (y 1) (y 2)
    let dgam := dgammaSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
      (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1))
      (α_tt (x 0) (x 1)) (α_tr (x 0) (x 1)) (α_rr (x 0) (x 1))
      (β_tt (x 0) (x 1)) (β_tr (x 0) (x 1)) (β_rr (x 0) (x 1)) (x 1) (x 2)
    let gam := gammaSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
      (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1)) (x 1) (x 2)
    ∃ dE : Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ p mu nu : Fin 4,
        HasDerivAt (fun s =>
          let y := update4 x p s
          einstein4 (g_fn y) (gInv_fn y)
            (gammaSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
              (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1)) (y 1) (y 2))
            (dgammaSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
              (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1))
              (α_tt (y 0) (y 1)) (α_tr (y 0) (y 1)) (α_rr (y 0) (y 1))
              (β_tt (y 0) (y 1)) (β_tr (y 0) (y 1)) (β_rr (y 0) (y 1)) (y 1) (y 2)) mu nu)
          (dE p mu nu) (x p)) ∧
      (∀ nu : Fin 4, divCov2Down4 (gInv_fn x) gam (einstein4 (g_fn x) (gInv_fn x) gam dgam) dE nu = 0) := by
  intro g_fn gInv_fn dgam gam
  let dg_fn : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
    dgSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
      (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1)) (y 1) (y 2)
  let d2g_fn : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
    d2gSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
      (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1))
      (α_tt (y 0) (y 1)) (α_tr (y 0) (y 1)) (α_rr (y 0) (y 1))
      (β_tt (y 0) (y 1)) (β_tr (y 0) (y 1)) (β_rr (y 0) (y 1)) (y 1) (y 2)
  let d3g_x : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    d3gSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
      (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1))
      (α_tt (x 0) (x 1)) (α_tr (x 0) (x 1)) (α_rr (x 0) (x 1))
      (β_tt (x 0) (x 1)) (β_tr (x 0) (x 1)) (β_rr (x 0) (x 1))
      (α_ttt (x 0) (x 1)) (α_ttr (x 0) (x 1)) (α_trr (x 0) (x 1)) (α_rrr (x 0) (x 1))
      (β_ttt (x 0) (x 1)) (β_ttr (x 0) (x 1)) (β_trr (x 0) (x 1)) (β_rrr (x 0) (x 1))
      (x 1) (x 2)
  have hcond : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), (update4 x p s 1) ≠ 0 ∧ Real.sin (update4 x p s 2) ≠ 0 := by
    intro p
    rcases fin4_cases p with rfl | rfl | rfl | rfl
    · exact Eventually.of_forall fun _ =>
        ⟨by simp [update4]; exact (lt_of_le_of_lt hr0 hx1).ne', by simp [update4, hs]⟩
    · filter_upwards [isOpen_Ioi.mem_nhds hx1] with s hs_gt
      exact ⟨by simp [update4]; exact (lt_of_le_of_lt hr0 hs_gt).ne', by simp [update4, hs]⟩
    · filter_upwards [(isOpen_ne.preimage Real.continuous_sin).mem_nhds hs] with s hs_s
      exact ⟨by simp [update4]; exact (lt_of_le_of_lt hr0 hx1).ne', by simpa [update4] using hs_s⟩
    · exact Eventually.of_forall fun _ =>
        ⟨by simp [update4]; exact (lt_of_le_of_lt hr0 hx1).ne', by simp [update4, hs]⟩
  have hinv_nbhd : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), g_fn (update4 x p s) * gInv_fn (update4 x p s) = 1 := by
    intro p
    filter_upwards [hcond p] with s ⟨hr_ne, hs_ne⟩
    exact gSphTD4_mul_inv _ _ _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _) hr_ne hs_ne
  have h_dg : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ a b : Fin 4,
      HasDerivAt (fun u => g_fn (update4 x p u) a b) (dg_fn (update4 x p s) p a b) s := by
    intro p
    rcases fin4_cases p with rfl | rfl | rfl | rfl
    · refine Eventually.of_forall fun s a b => ?_
      have ha : HasDerivAt (fun u => Real.exp (2 * α u (x 1)))
          (2 * α_t s (x 1) * Real.exp (2 * α s (x 1))) s := exp2_hasDerivAt (h1_t s (x 1) hx1).1
      have hb : HasDerivAt (fun u => Real.exp (2 * β u (x 1)))
          (2 * β_t s (x 1) * Real.exp (2 * β s (x 1))) s := exp2_hasDerivAt (h1_t s (x 1) hx1).2
      fin_cases a <;> fin_cases b <;>
        simp [g_fn, dg_fn, gSphTD4, dgSphTD4, update4] <;>
        first
          | exact hasDerivAt_const _ _
          | (refine ha.neg.congr_deriv ?_; ring)
          | (refine hb.congr_deriv ?_; ring)
    · filter_upwards [isOpen_Ioi.mem_nhds hx1] with s hs_gt a b
      have ha : HasDerivAt (fun u => Real.exp (2 * α (x 0) u))
          (2 * α_r (x 0) s * Real.exp (2 * α (x 0) s)) s := exp2_hasDerivAt (h1_r (x 0) s hs_gt).1
      have hb : HasDerivAt (fun u => Real.exp (2 * β (x 0) u))
          (2 * β_r (x 0) s * Real.exp (2 * β (x 0) s)) s := exp2_hasDerivAt (h1_r (x 0) s hs_gt).2
      have hr2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
        refine ((hasDerivAt_id' s).fun_pow 2).congr_deriv ?_; ring
      have hr2s2 : HasDerivAt (fun u : ℝ => u ^ 2 * Real.sin (x 2) ^ 2) (2 * s * Real.sin (x 2) ^ 2) s := by
        refine (((hasDerivAt_id' s).fun_pow 2).mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
      fin_cases a <;> fin_cases b <;>
        simp [g_fn, dg_fn, gSphTD4, dgSphTD4, update4] <;>
        first
          | exact hasDerivAt_const _ _
          | (refine ha.neg.congr_deriv ?_; ring)
          | (refine hb.congr_deriv ?_; ring)
          | exact hr2
          | exact hr2s2
    · refine Eventually.of_forall fun s a b => ?_
      have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin s * Real.cos s) s := by
        refine ((Real.hasDerivAt_sin s).fun_pow 2).congr_deriv ?_; ring
      have hth : HasDerivAt (fun θ => x 1 ^ 2 * Real.sin θ ^ 2)
          (2 * x 1 ^ 2 * Real.sin s * Real.cos s) s := by
        refine ((hasDerivAt_const s (x 1 ^ 2)).mul hs2).congr_deriv ?_; ring
      fin_cases a <;> fin_cases b <;>
        simp [g_fn, dg_fn, gSphTD4, dgSphTD4, update4] <;>
        first
          | exact hasDerivAt_const _ _
          | exact hth
    · refine Eventually.of_forall fun s a b => ?_
      fin_cases a <;> fin_cases b <;>
        simp [g_fn, dg_fn, gSphTD4, dgSphTD4, update4] <;>
        exact hasDerivAt_const _ _
  have h_dg_sym : ∀ (y : Fin 4 → ℝ) (q a b : Fin 4), dg_fn y q a b = dg_fn y q b a :=
    fun _ q a b => dgSphTD4_sym _ _ _ _ _ _ _ _ q a b
  have h_d2g_sym : ∀ (y : Fin 4 → ℝ) (q r' a b : Fin 4), d2g_fn y q r' a b = d2g_fn y q r' b a :=
    fun _ q r' a b => d2gSphTD4_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ q r' a b
  have h_d2g_comm : ∀ q r' a b : Fin 4, d2g_fn x q r' a b = d2g_fn x r' q a b :=
    fun q r' a b => d2gSphTD4_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _ q r' a b
  have h_d3g_sym : ∀ p q r' a b : Fin 4, d3g_x p q r' a b = d3g_x p q r' b a :=
    fun p q r' a b => d3gSphTD4_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q r' a b
  have h_d3g_comm12 : ∀ p q r' a b : Fin 4, d3g_x p q r' a b = d3g_x q p r' a b :=
    fun p q r' a b => d3gSphTD4_comm12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q r' a b
  have h_d3g_comm23 : ∀ p q r' a b : Fin 4, d3g_x p q r' a b = d3g_x p r' q a b :=
    fun p q r' a b => d3gSphTD4_comm23 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q r' a b
  have h_dg_deriv : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ q a b : Fin 4,
      HasDerivAt (fun u => dg_fn (update4 x p u) q a b) (d2g_fn (update4 x p s) p q a b) s := by
    intro p
    rcases fin4_cases p with rfl | rfl | rfl | rfl
    · refine Eventually.of_forall fun s q a b => ?_
      have ha : HasDerivAt (fun u => Real.exp (2 * α u (x 1)))
          (2 * α_t s (x 1) * Real.exp (2 * α s (x 1))) s := exp2_hasDerivAt (h1_t s (x 1) hx1).1
      have hb : HasDerivAt (fun u => Real.exp (2 * β u (x 1)))
          (2 * β_t s (x 1) * Real.exp (2 * β s (x 1))) s := exp2_hasDerivAt (h1_t s (x 1) hx1).2
      have h2t := h2_t s (x 1) hx1
      have h00a := ((h2t.1.const_mul 2).mul ha).neg
      have h00b := (h2t.2.2.1.const_mul 2).mul hb
      have h10a := ((h2t.2.1.const_mul 2).mul ha).neg
      have h10b := (h2t.2.2.2.const_mul 2).mul hb
      fin_cases q <;> fin_cases a <;> fin_cases b <;>
        simp [dg_fn, d2g_fn, dgSphTD4, d2gSphTD4, update4] <;>
        first
          | exact hasDerivAt_const _ _
          | (refine h00a.congr_deriv ?_; ring)
          | (refine h00b.congr_deriv ?_; ring)
          | (refine h10a.congr_deriv ?_; ring)
          | (refine h10b.congr_deriv ?_; ring)
    · filter_upwards [isOpen_Ioi.mem_nhds hx1] with s hs_gt q a b
      have ha : HasDerivAt (fun u => Real.exp (2 * α (x 0) u))
          (2 * α_r (x 0) s * Real.exp (2 * α (x 0) s)) s := exp2_hasDerivAt (h1_r (x 0) s hs_gt).1
      have hb : HasDerivAt (fun u => Real.exp (2 * β (x 0) u))
          (2 * β_r (x 0) s * Real.exp (2 * β (x 0) s)) s := exp2_hasDerivAt (h1_r (x 0) s hs_gt).2
      have h2r := h2_r (x 0) s hs_gt
      have h00a := ((h2r.1.const_mul 2).mul ha).neg
      have h00b := (h2r.2.2.1.const_mul 2).mul hb
      have h10a := ((h2r.2.1.const_mul 2).mul ha).neg
      have h10b := (h2r.2.2.2.const_mul 2).mul hb
      have h2r_1 : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
        refine ((hasDerivAt_id' s).const_mul 2).congr_deriv ?_; ring
      have h2r_2 : HasDerivAt (fun u : ℝ => 2 * u * Real.sin (x 2) ^ 2) (2 * Real.sin (x 2) ^ 2) s := by
        refine (((hasDerivAt_id' s).const_mul 2).mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
      have h2r_3 : HasDerivAt (fun u : ℝ => 2 * u ^ 2 * Real.sin (x 2) * Real.cos (x 2))
          (4 * s * Real.sin (x 2) * Real.cos (x 2)) s := by
        refine (((((hasDerivAt_id' s).fun_pow 2).const_mul 2).mul_const (Real.sin (x 2))).mul_const
          (Real.cos (x 2))).congr_deriv ?_
        ring
      fin_cases q <;> fin_cases a <;> fin_cases b <;>
        simp [dg_fn, d2g_fn, dgSphTD4, d2gSphTD4, update4] <;>
        first
          | exact hasDerivAt_const _ _
          | (refine h00a.congr_deriv ?_; ring)
          | (refine h00b.congr_deriv ?_; ring)
          | (refine h10a.congr_deriv ?_; ring)
          | (refine h10b.congr_deriv ?_; ring)
          | exact h2r_1
          | exact h2r_2
          | exact h2r_3
    · refine Eventually.of_forall fun s q a b => ?_
      have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin s * Real.cos s) s := by
        refine ((Real.hasDerivAt_sin s).fun_pow 2).congr_deriv ?_; ring
      have h1_33 : HasDerivAt (fun θ => 2 * x 1 * Real.sin θ ^ 2)
          (4 * x 1 * Real.sin s * Real.cos s) s := by
        refine (hs2.const_mul (2 * x 1)).congr_deriv ?_; ring
      have h2_33 : HasDerivAt (fun θ => 2 * x 1 ^ 2 * Real.sin θ * Real.cos θ)
          (2 * x 1 ^ 2 * (Real.cos s ^ 2 - Real.sin s ^ 2)) s := by
        have heq : (fun θ => 2 * x 1 ^ 2 * Real.sin θ * Real.cos θ) =
            fun θ => (2 * x 1 ^ 2) * (Real.sin θ * Real.cos θ) := by ext θ; ring
        have hsc : HasDerivAt (fun θ => Real.sin θ * Real.cos θ) (Real.cos s ^ 2 - Real.sin s ^ 2) s := by
          refine ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s)).congr_deriv ?_; ring
        rw [heq]
        refine (hsc.const_mul (2 * x 1 ^ 2)).congr_deriv ?_; ring
      fin_cases q <;> fin_cases a <;> fin_cases b <;>
        simp [dg_fn, d2g_fn, dgSphTD4, d2gSphTD4, update4] <;>
        first
          | exact hasDerivAt_const _ _
          | exact h1_33
          | exact h2_33
    · refine Eventually.of_forall fun s q a b => ?_
      fin_cases q <;> fin_cases a <;> fin_cases b <;>
        simp [dg_fn, d2g_fn, dgSphTD4, d2gSphTD4, update4] <;>
        exact hasDerivAt_const _ _
  have h_d2g_deriv : ∀ p q r' a b : Fin 4,
      HasDerivAt (fun u => d2g_fn (update4 x p u) q r' a b) (d3g_x p q r' a b) (x p) := by
    intro p q r' a b
    rcases fin4_cases p with rfl | rfl | rfl | rfl
    · exact d2gSphTD4_hasDerivAt_p0 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr
        α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr x
        (h1_t (x 0) (x 1) hx1) (h2_t (x 0) (x 1) hx1) (h3_t (x 0) (x 1) hx1) q r' a b
    · exact d2gSphTD4_hasDerivAt_p1 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr
        α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr x
        (h1_r (x 0) (x 1) hx1) (h2_r (x 0) (x 1) hx1) (h3_r (x 0) (x 1) hx1) q r' a b
    · exact d2gSphTD4_hasDerivAt_p2 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr
        α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr x q r' a b
    · exact d2gSphTD4_hasDerivAt_p3 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr
        α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr x q r' a b
  have hmain := bianchi_contracted_hasDerivAt
    (fun (y : Fin 4 → ℝ) (a b : Fin 4) => by simp only [g_fn, gSphTD4]; exact diagonal_symm _ a b)
    (fun (y : Fin 4 → ℝ) (a b : Fin 4) => by simp only [gInv_fn, gSphTD4Inv]; exact diagonal_symm _ a b)
    hinv_nbhd h_dg_sym h_d2g_sym h_d2g_comm h_d3g_sym h_d3g_comm12 h_d3g_comm23
    h_dg h_dg_deriv h_d2g_deriv
  have hkos_eq_nbhd : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p),
      let y := update4 x p s
      koszul4 (gInv_fn y) (dg_fn y) =
        gammaSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
          (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1)) (y 1) (y 2) := by
    intro p
    filter_upwards [hcond p] with s ⟨hr_ne, hs_ne⟩
    exact koszul4_gSphTD4_eq _ _ _ _ _ _ _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _) hr_ne hs_ne
  have hkos_eq_x : koszul4 (gInv_fn x) (dg_fn x) = gam :=
    koszul4_gSphTD4_eq _ _ _ _ _ _ _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _)
      (lt_of_le_of_lt hr0 hx1).ne' hs
  have hdkos_eq_x : dkoszul4 (gInv_fn x) (dg_fn x) (d2g_fn x) = dgam :=
    dkoszul4_gSphTD4_eq _ _ _ _ _ _ _ _ _ _ _ _ (x 1) (x 2)
      (Real.exp_ne_zero _) (Real.exp_ne_zero _) (lt_of_le_of_lt hr0 hx1).ne' hs
  have hdkos_eq_nbhd : ∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p),
      let y := update4 x p s
      dkoszul4 (gInv_fn y) (dg_fn y) (d2g_fn y) =
        dgammaSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
          (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1))
          (α_tt (y 0) (y 1)) (α_tr (y 0) (y 1)) (α_rr (y 0) (y 1))
          (β_tt (y 0) (y 1)) (β_tr (y 0) (y 1)) (β_rr (y 0) (y 1)) (y 1) (y 2) := by
    intro p
    filter_upwards [hcond p] with s ⟨hr_ne, hs_ne⟩
    exact dkoszul4_gSphTD4_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Real.exp_ne_zero _) (Real.exp_ne_zero _) hr_ne hs_ne
  refine ⟨deinstein4 (g_fn x) (gInv_fn x) (dg_fn x) (dgInvOfDg (gInv_fn x) (dg_fn x))
      gam dgam (d2koszul4 (gInv_fn x) (dg_fn x) (d2g_fn x) d3g_x),
    fun p mu nu => ?_, fun nu => ?_⟩
  · refine ((hmain.1 p mu nu).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hkos_eq_x, hdkos_eq_x]
    · filter_upwards [(hkos_eq_nbhd p).and (hdkos_eq_nbhd p)] with s ⟨hk, hdk⟩
      simp only [hk, hdk]
  · have hb := hmain.2 nu
    rw [hkos_eq_x, hdkos_eq_x] at hb
    exact hb

/-! ## §4B. Exact `3+1` ADM Hamiltonian & Momentum Constraints on General `(N, gamma_ij)`, `gSphTD4`, & `gPG4` -/

/-- Block `(1 + 3)` zero-shift `4D` metric `ds^2 = -N^2 dt^2 + gamma_{ij} dx^i dx^j`. -/
def gADM0 (N : ℝ) (gam3 : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun mu nu =>
    Fin.cases (Fin.cases (-(N ^ 2)) (fun _ => 0) nu)
      (fun i => Fin.cases 0 (fun j => gam3 i j) nu) mu

/-- Inverse block `(1 + 3)` zero-shift `4D` metric `diag(-(N^2)^{-1}, gamma^{ij})`. -/
noncomputable def gADM0Inv (N : ℝ) (gam3Inv : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun mu nu =>
    Fin.cases (Fin.cases (-(N ^ 2)⁻¹) (fun _ => 0) nu)
      (fun i => Fin.cases 0 (fun j => gam3Inv i j) nu) mu

/-- Coordinate first partial derivatives `d_mu (gADM0 N gam3)_{alpha beta}`. -/
def dgADM0 (N Nt : ℝ) (Nx : Fin 3 → ℝ)
    (dgam_t : Matrix (Fin 3) (Fin 3) ℝ) (dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.cases
    (Matrix.of fun mu nu =>
      Fin.cases (Fin.cases (-(2 * N * Nt)) (fun _ => 0) nu)
        (fun i => Fin.cases 0 (fun j => dgam_t i j) nu) mu)
    (fun k => Matrix.of fun mu nu =>
      Fin.cases (Fin.cases (-(2 * N * Nx k)) (fun _ => 0) nu)
        (fun i => Fin.cases 0 (fun j => dgam_x k i j) nu) mu)

/-- Coordinate second partial derivatives `d_p d_q (gADM0 N gam3)_{alpha beta}`. -/
def d2gADM0 (N Nt Ntt : ℝ) (Nx Ntx : Fin 3 → ℝ) (Nxx : Matrix (Fin 3) (Fin 3) ℝ)
    (_dgam_t dgam_tt : Matrix (Fin 3) (Fin 3) ℝ)
    (_dgam_x dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.cases
    (Fin.cases
      (Matrix.of fun mu nu =>
        Fin.cases (Fin.cases (-(2 * (Nt ^ 2 + N * Ntt))) (fun _ => 0) nu)
          (fun i => Fin.cases 0 (fun j => dgam_tt i j) nu) mu)
      (fun q => Matrix.of fun mu nu =>
        Fin.cases (Fin.cases (-(2 * (Nt * Nx q + N * Ntx q))) (fun _ => 0) nu)
          (fun i => Fin.cases 0 (fun j => dgam_tx q i j) nu) mu))
    (fun p => Fin.cases
      (Matrix.of fun mu nu =>
        Fin.cases (Fin.cases (-(2 * (Nt * Nx p + N * Ntx p))) (fun _ => 0) nu)
          (fun i => Fin.cases 0 (fun j => dgam_tx p i j) nu) mu)
      (fun q => Matrix.of fun mu nu =>
        Fin.cases (Fin.cases (-(2 * (Nx p * Nx q + N * Nxx p q))) (fun _ => 0) nu)
          (fun i => Fin.cases 0 (fun j => dgam_xx p q i j) nu) mu))

private lemma sum_fin4_succ {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ i : Fin 4, f i) = f 0 + ∑ i : Fin 3, f i.succ :=
  Fin.sum_univ_succ f

/-- `3D` spatial Koszul Christoffel symbols `{}^{(3)}Gamma^lam_{mu nu}`. -/
noncomputable def koszul3 (gam3Inv : Matrix (Fin 3) (Fin 3) ℝ)
    (dg3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (lam mu nu : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ rho : Fin 3, gam3Inv lam rho * (dg3 mu nu rho + dg3 nu mu rho - dg3 rho mu nu)

/-- Spatial partial derivative `d_p gam^{a b} = -(gamInv * d_p gam * gamInv)^{a b}`. -/
noncomputable def dgInv3OfDg (gam3Inv : Matrix (Fin 3) (Fin 3) ℝ)
    (dg3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(gam3Inv * dg3 p * gam3Inv)

/-- Spatial partial derivative `d_p ({}^{(3)}Gamma^lam_{mu nu})`. -/
noncomputable def dkoszul3 (gam3Inv : Matrix (Fin 3) (Fin 3) ℝ)
    (dg3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (d2g3 : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (p lam mu nu : Fin 3) : ℝ :=
  let dgI := dgInv3OfDg gam3Inv dg3 p
  (1 / 2 : ℝ) * ∑ rho : Fin 3,
    (dgI lam rho * (dg3 mu nu rho + dg3 nu mu rho - dg3 rho mu nu) +
      gam3Inv lam rho * (d2g3 p mu nu rho + d2g3 p nu mu rho - d2g3 p rho mu nu))

/-- `3D` spatial Ricci tensor `{}^{(3)}R_{i j}`. -/
noncomputable def ricci3 (gam3Chr : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (dgam3Chr : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (mu nu : Fin 3) : ℝ :=
  ∑ lam : Fin 3,
    (dgam3Chr lam lam mu nu - dgam3Chr nu lam mu lam +
      ∑ sig : Fin 3, gam3Chr lam lam sig * gam3Chr sig mu nu -
      ∑ sig : Fin 3, gam3Chr lam nu sig * gam3Chr sig mu lam)

/-- `3D` spatial Ricci scalar `{}^{(3)}R = sum_{i j} gam^{ij} {}^{(3)}R_{ij}`. -/
noncomputable def ricciScalar3 (gam3Inv : Matrix (Fin 3) (Fin 3) ℝ)
    (R3 : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * R3 i j

/-- Zero-shift `3+1` extrinsic curvature `K_{ij} = -(1 / (2 N)) d_t gamma_{ij}`. -/
noncomputable def extrinsicK0 (N : ℝ) (dgam_t : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -(1 / (2 * N)) • dgam_t

/-- Spatial partial derivative `d_k K_{ij}` for zero-shift `(N, gamma_ij)`. -/
noncomputable def dExtrinsicK0_x (N : ℝ) (Nx : Fin 3 → ℝ)
    (dgam_t : Matrix (Fin 3) (Fin 3) ℝ) (dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => -((dgam_tx k i j * N - dgam_t i j * Nx k) / (2 * N ^ 2))

/-- Mean extrinsic curvature trace `K = sum_{ij} gam^{ij} K_{ij}`. -/
noncomputable def admKTrace (gam3Inv K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * K i j

/-- Extrinsic curvature squared contraction `K_{ij} K^{ij}`. -/
noncomputable def admKSq (gam3Inv K : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
    gam3Inv i p * gam3Inv j q * K i j * K p q

/-- `3D` spatial covariant divergence `D_j (K^j_i - delta^j_i K) = g^{jl} D_j K_{li} - D_i K`. -/
noncomputable def admMomDiv (gam3Inv : Matrix (Fin 3) (Fin 3) ℝ)
    (dg3Inv : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (gam3Chr : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (dK_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) : ℝ :=
  (∑ j : Fin 3, ∑ l : Fin 3, gam3Inv j l *
    (dK_x j l i - ∑ s : Fin 3, (gam3Chr s j l * K s i + gam3Chr s j i * K l s))) -
  ∑ a : Fin 3, ∑ b : Fin 3, (dg3Inv i a b * K a b + gam3Inv a b * dK_x i a b)

/-- Future-directed unit normal `n^mu = (1 / N, 0, 0, 0)` for zero-shift `3+1` slice. -/
noncomputable def nUnitADM0 (N : ℝ) : Fin 4 → ℝ := ![1 / N, 0, 0, 0]

private lemma covDeriv_g3_zero {gam3 gam3Inv : Matrix (Fin 3) (Fin 3) ℝ}
    {dg3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hg3_sym : ∀ a b : Fin 3, gam3 a b = gam3 b a) (hinv3 : gam3 * gam3Inv = 1)
    (hdg3_sym : ∀ p a b : Fin 3, dg3 p a b = dg3 p b a) (p a b : Fin 3) :
    dg3 p a b = ∑ l : Fin 3, (gam3 l b * koszul3 gam3Inv dg3 l p a +
      gam3 a l * koszul3 gam3Inv dg3 l p b) := by
  have ht1 : (∑ l : Fin 3, gam3 l b * koszul3 gam3Inv dg3 l p a) =
      (1 / 2 : ℝ) * (dg3 p a b + dg3 a p b - dg3 b p a) := by
    simp only [koszul3, Finset.mul_sum]
    have hs : (∑ l : Fin 3, ∑ r : Fin 3,
          gam3 l b * ((1 / 2 : ℝ) * (gam3Inv l r * (dg3 p a r + dg3 a p r - dg3 r p a)))) =
        (1 / 2 : ℝ) * ∑ r : Fin 3, (∑ l : Fin 3, gam3 b l * gam3Inv l r) *
          (dg3 p a r + dg3 a p r - dg3 r p a) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [hg3_sym l b]; ring
    rw [hs, sum_kron_left hinv3 (fun r => dg3 p a r + dg3 a p r - dg3 r p a) b]
  have ht2 : (∑ l : Fin 3, gam3 a l * koszul3 gam3Inv dg3 l p b) =
      (1 / 2 : ℝ) * (dg3 p b a + dg3 b p a - dg3 a p b) := by
    simp only [koszul3, Finset.mul_sum]
    have hs : (∑ l : Fin 3, ∑ r : Fin 3,
          gam3 a l * ((1 / 2 : ℝ) * (gam3Inv l r * (dg3 p b r + dg3 b p r - dg3 r p b)))) =
        (1 / 2 : ℝ) * ∑ r : Fin 3, (∑ l : Fin 3, gam3 a l * gam3Inv l r) *
          (dg3 p b r + dg3 b p r - dg3 r p b) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hs, sum_kron_left hinv3 (fun r => dg3 p b r + dg3 b p r - dg3 r p b) a]
  rw [Finset.sum_add_distrib, ht1, ht2, hdg3_sym p b a]
  ring

private lemma covDeriv_gInv3_zero {gam3 gam3Inv : Matrix (Fin 3) (Fin 3) ℝ}
    {dg3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hg3_sym : ∀ a b : Fin 3, gam3 a b = gam3 b a)
    (hg3Inv_sym : ∀ a b : Fin 3, gam3Inv a b = gam3Inv b a)
    (hinv3 : gam3 * gam3Inv = 1)
    (hdg3_sym : ∀ p a b : Fin 3, dg3 p a b = dg3 p b a) (p a b : Fin 3) :
    dgInv3OfDg gam3Inv dg3 p a b + ∑ l : Fin 3, koszul3 gam3Inv dg3 a p l * gam3Inv l b +
      ∑ l : Fin 3, koszul3 gam3Inv dg3 b p l * gam3Inv a l = 0 := by
  have hinvL : gam3Inv * gam3 = 1 := mul_left_eq_one_of_sym hg3_sym hg3Inv_sym hinv3
  let gam := koszul3 gam3Inv dg3
  have hdgI : dgInv3OfDg gam3Inv dg3 p a b =
      -∑ i : Fin 3, ∑ j : Fin 3, gam3Inv a i * dg3 p i j * gam3Inv j b := by
    simp only [dgInv3OfDg, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
  have hsub : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv a i * dg3 p i j * gam3Inv j b) =
      (∑ l : Fin 3, gam a p l * gam3Inv l b) + (∑ l : Fin 3, gam b p l * gam3Inv a l) := by
    have heq : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv a i * dg3 p i j * gam3Inv j b) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          (gam3Inv a i * gam3 l j * gam3Inv j b * gam l p i +
           gam3Inv a i * gam3 i l * gam3Inv j b * gam l p j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [covDeriv_g3_zero hg3_sym hinv3 hdg3_sym p i j, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [heq]
    simp_rw [Finset.sum_add_distrib]
    have hp1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          gam3Inv a i * gam3 l j * gam3Inv j b * gam l p i) =
        ∑ l : Fin 3, gam b p l * gam3Inv a l := by
      rw [Finset.sum_comm]
      have hmid : (∑ j : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3,
            gam3Inv a i * gam3 l j * gam3Inv j b * gam l p i) =
          ∑ i : Fin 3, gam3Inv a i * ∑ l : Fin 3, (∑ j : Fin 3, gam3 l j * gam3Inv j b) * gam l p i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmid]
      simp_rw [sum_kron_right hinv3]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hp2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
          gam3Inv a i * gam3 i l * gam3Inv j b * gam l p j) =
        ∑ l : Fin 3, gam a p l * gam3Inv l b := by
      have hmid : (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
            gam3Inv a i * gam3 i l * gam3Inv j b * gam l p j) =
          ∑ j : Fin 3, gam3Inv j b * ∑ l : Fin 3, (∑ i : Fin 3, gam3Inv a i * gam3 i l) * gam l p j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmid]
      simp_rw [sum_kron_left hinvL]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hp1, hp2, add_comm]
  rw [hdgI, hsub]
  ring

private lemma adm_constraints_abstract
    (N Nt Ntt : ℝ) (Nx Ntx : Fin 3 → ℝ) (Nxx : Matrix (Fin 3) (Fin 3) ℝ)
    (gam3 gam3Inv dgam_t dgam_tt : Matrix (Fin 3) (Fin 3) ℝ)
    (dgam_x dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hN : N ≠ 0)
    (hg3_sym : ∀ i j : Fin 3, gam3 i j = gam3 j i)
    (hg3Inv_sym : ∀ i j : Fin 3, gam3Inv i j = gam3Inv j i)
    (hinv3 : gam3 * gam3Inv = 1)
    (hdt_sym : ∀ i j : Fin 3, dgam_t i j = dgam_t j i)
    (hdx_sym : ∀ k i j : Fin 3, dgam_x k i j = dgam_x k j i)
    (hdtx_sym : ∀ k i j : Fin 3, dgam_tx k i j = dgam_tx k j i) :
    let g4 := gADM0 N gam3
    let g4Inv := gADM0Inv N gam3Inv
    let dg4 := dgADM0 N Nt Nx dgam_t dgam_x
    let d2g4 := d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx
    let gam4 := koszul4 g4Inv dg4
    let dgam4 := dkoszul4 g4Inv dg4 d2g4
    let G4 := einstein4 g4 g4Inv gam4 dgam4
    let K := extrinsicK0 N dgam_t
    let dK_x := dExtrinsicK0_x N Nx dgam_t dgam_tx
    let dg3Inv := dgInv3OfDg gam3Inv dgam_x
    let gam3Chr := koszul3 gam3Inv dgam_x
    let dgam3Chr := dkoszul3 gam3Inv dgam_x dgam_xx
    let Rsc3 := ricciScalar3 gam3Inv (ricci3 gam3Chr dgam3Chr)
    let n := nUnitADM0 N
    g4 * g4Inv = 1 ∧
    (2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
      Rsc3 + admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K) ∧
    (∀ i : Fin 3, -∑ mu : Fin 4, n mu * G4 mu i.succ =
      admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i) := by
  intro g4 g4Inv dg4 d2g4 gam4 dgam4 G4 K dK_x dg3Inv gam3Chr dgam3Chr Rsc3 n
  have hmul4 : g4 * g4Inv = 1 := by
    ext mu nu
    refine Fin.cases ?_ (fun i => ?_) mu <;> refine Fin.cases ?_ (fun j => ?_) nu
    · simp [g4, g4Inv, gADM0, gADM0Inv, Matrix.mul_apply, sum_fin4_succ]
      field_simp [hN]
    · simp [g4, g4Inv, gADM0, gADM0Inv, Matrix.mul_apply, sum_fin4_succ, (Fin.succ_ne_zero j).symm]
    · simp [g4, g4Inv, gADM0, gADM0Inv, Matrix.mul_apply, sum_fin4_succ, Fin.succ_ne_zero i]
    · have hij := congrFun (congrFun hinv3 i) j
      simpa [g4, g4Inv, gADM0, gADM0Inv, Matrix.mul_apply, sum_fin4_succ, Matrix.one_apply] using hij
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have hK_sym : ∀ i j : Fin 3, K i j = K j i := fun i j => by
    simp only [K, extrinsicK0, Matrix.smul_apply, smul_eq_mul, hdt_sym i j]
  have hg3c_sym : ∀ k i j : Fin 3, gam3Chr k i j = gam3Chr k j i := fun k i j => by
    dsimp only [gam3Chr, koszul3]; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hdx_sym r i j]; ring
  have hdg4_sym : ∀ p mu nu : Fin 4, dg4 p mu nu = dg4 p nu mu := by
    intro p mu nu
    refine Fin.cases ?_ (fun k => ?_) p <;>
      refine Fin.cases ?_ (fun i => ?_) mu <;>
      refine Fin.cases ?_ (fun j => ?_) nu <;>
      simp [dg4, dgADM0, hdt_sym, hdx_sym]
  -- 6 block formulas for gam4:
  have hgam_000 : gam4 0 0 0 = Nt / N := by
    simp [gam4, koszul4, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0]
    field_simp [hN]
  have hgam_00s : ∀ j : Fin 3, gam4 0 0 j.succ = Nx j / N := fun j => by
    simp [gam4, koszul4, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0]
    field_simp [hN]
  have hgam_0s0 : ∀ j : Fin 3, gam4 0 j.succ 0 = Nx j / N := fun j => by
    dsimp only [gam4]; rw [koszul_sym_23 g4Inv hdg4_sym]; exact hgam_00s j
  have hgam_0ij : ∀ i j : Fin 3, gam4 0 i.succ j.succ = -(K i j) / N := fun i j => by
    simp [gam4, koszul4, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0, K, extrinsicK0]
    field_simp [hN]
  have hgam_k00 : ∀ k : Fin 3, gam4 k.succ 0 0 = N * ∑ l : Fin 3, gam3Inv k l * Nx l := fun k => by
    simp [gam4, koszul4, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hgam_k0j : ∀ k j : Fin 3, gam4 k.succ 0 j.succ = -N * ∑ l : Fin 3, gam3Inv k l * K l j :=
    fun k j => by
      simp [gam4, koszul4, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0, K, extrinsicK0,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [hdt_sym j l]; field_simp [hN]
  have hgam_kj0 : ∀ k j : Fin 3, gam4 k.succ j.succ 0 = -N * ∑ l : Fin 3, gam3Inv k l * K l j :=
    fun k j => by dsimp only [gam4]; rw [koszul_sym_23 g4Inv hdg4_sym]; exact hgam_k0j k j
  have hgam_kij : ∀ k i j : Fin 3, gam4 k.succ i.succ j.succ = gam3Chr k i j := fun k i j => by
    simp [gam4, koszul4, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0, gam3Chr, koszul3]
  -- Block entries for dgInvOfDg g4Inv dg4:
  have hdgI_00_0 : dgInvOfDg g4Inv dg4 0 0 0 = 2 * Nt / N ^ 3 := by
    simp [dgInvOfDg, Matrix.mul_apply, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0]
    field_simp [hN]
  have hdgI_00_k : ∀ k : Fin 3, dgInvOfDg g4Inv dg4 k.succ 0 0 = 2 * Nx k / N ^ 3 := fun k => by
    simp [dgInvOfDg, Matrix.mul_apply, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0]
    field_simp [hN]
  have hdgI_0j : ∀ p : Fin 4, ∀ j : Fin 3, dgInvOfDg g4Inv dg4 p 0 j.succ = 0 := fun p j => by
    refine Fin.cases ?_ (fun k => ?_) p <;>
      simp [dgInvOfDg, Matrix.mul_apply, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0]
  have hdgI_i0 : ∀ p : Fin 4, ∀ i : Fin 3, dgInvOfDg g4Inv dg4 p i.succ 0 = 0 := fun p i => by
    refine Fin.cases ?_ (fun k => ?_) p <;>
      simp [dgInvOfDg, Matrix.mul_apply, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0]
  have hdgI_0_ij : ∀ i j : Fin 3, dgInvOfDg g4Inv dg4 0 i.succ j.succ =
      -(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv i a * dgam_t a b * gam3Inv b j) := fun i j => by
    simp [dgInvOfDg, Matrix.mul_apply, sum_fin4_succ, g4Inv, dg4, gADM0Inv, dgADM0, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdgI_k_ij : ∀ k i j : Fin 3, dgInvOfDg g4Inv dg4 k.succ i.succ j.succ = dg3Inv k i j :=
    fun k i j => by
      simp [dgInvOfDg, dg3Inv, dgInv3OfDg, Matrix.mul_apply, sum_fin4_succ,
        g4Inv, dg4, gADM0Inv, dgADM0]
  -- Needed block entries for dgam4:
  have hdgam_000j : ∀ j : Fin 3, dgam4 0 0 0 j.succ = (Ntx j * N - Nx j * Nt) / N ^ 2 := fun j => by
    dsimp only [dgam4, dkoszul4]
    simp only [sum_fin4_succ, hdgI_00_0, hdgI_0j]
    simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0]
    field_simp [hN]; ring
  have hdgam_i000 : ∀ i : Fin 3, dgam4 i.succ 0 0 0 = (Ntx i * N - Nt * Nx i) / N ^ 2 := fun i => by
    dsimp only [dgam4, dkoszul4]
    simp only [sum_fin4_succ, hdgI_00_k, hdgI_0j]
    simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0]
    field_simp [hN]; ring
  have hdgam_i00j : ∀ i j : Fin 3, dgam4 i.succ 0 0 j.succ = (Nxx i j * N - Nx j * Nx i) / N ^ 2 :=
    fun i j => by
      dsimp only [dgam4, dkoszul4]
      simp only [sum_fin4_succ, hdgI_00_k, hdgI_0j]
      simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0]
      field_simp [hN]; ring
  have hdgam_i0j0 : ∀ i j : Fin 3, dgam4 i.succ 0 j.succ 0 = (Nxx i j * N - Nx j * Nx i) / N ^ 2 :=
    fun i j => by
      dsimp only [dgam4, dkoszul4]
      simp only [sum_fin4_succ, hdgI_00_k, hdgI_0j]
      simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0]
      field_simp [hN]; ring
  have hdgam_00ij : ∀ i j : Fin 3, dgam4 0 0 i.succ j.succ =
      dgam_tt i j / (2 * N ^ 2) - Nt * dgam_t i j / N ^ 3 := fun i j => by
    dsimp only [dgam4, dkoszul4]
    simp only [sum_fin4_succ, hdgI_00_0, hdgI_0j]
    simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0]
    field_simp [hN]; ring
  have hdgam_kk00 : ∀ k : Fin 3, dgam4 k.succ k.succ 0 0 =
      Nx k * (∑ m : Fin 3, gam3Inv k m * Nx m) +
        N * ∑ m : Fin 3, (dg3Inv k k m * Nx m + gam3Inv k m * Nxx k m) := fun k => by
    dsimp only [dgam4, dkoszul4]
    simp only [sum_fin4_succ, hdgI_i0, hdgI_k_ij, zero_mul]
    simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0]
    simp [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hdgam_0k0k : ∀ k : Fin 3, dgam4 0 k.succ 0 k.succ =
      (1 / 2 : ℝ) * ∑ m : Fin 3,
        ((-(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv k a * dgam_t a b * gam3Inv b m)) * dgam_t m k +
          gam3Inv k m * dgam_tt k m) := fun k => by
    dsimp only [dgam4, dkoszul4]
    simp only [sum_fin4_succ, hdgI_i0, hdgI_0_ij, zero_mul]
    simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0]
    congr 1; funext m; rw [hdt_sym k m]
  have hdgam_lk0j : ∀ l k j : Fin 3, dgam4 l.succ k.succ 0 j.succ =
      -(Nx l * ∑ m : Fin 3, gam3Inv k m * K m j +
        N * ∑ m : Fin 3, (dg3Inv l k m * K m j + gam3Inv k m * dK_x l m j)) := fun l k j => by
    dsimp only [dgam4, dkoszul4]
    simp only [sum_fin4_succ, hdgI_i0, hdgI_k_ij, zero_mul]
    simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0]
    have hK_eq : ∀ m : Fin 3, K m j = -(dgam_t m j / (2 * N)) := fun m => by
      simp [K, extrinsicK0]; ring
    have hdK_eq : ∀ m : Fin 3, dK_x l m j = -((dgam_tx l m j * N - dgam_t m j * Nx l) / (2 * N ^ 2)) :=
      fun m => rfl
    simp only [hK_eq, hdK_eq, Fin.sum_univ_three]
    rw [hdt_sym j 0, hdt_sym j 1, hdt_sym j 2, hdtx_sym l j 0, hdtx_sym l j 1, hdtx_sym l j 2]
    field_simp [hN]; ring
  have hdgam_mkij : ∀ m k i j : Fin 3, dgam4 m.succ k.succ i.succ j.succ = dgam3Chr m k i j :=
    fun m k i j => by
      dsimp only [dgam4, dkoszul4]
      simp only [sum_fin4_succ, hdgI_i0, hdgI_k_ij]
      simp [g4Inv, dg4, d2g4, gADM0Inv, dgADM0, d2gADM0, dg3Inv, dgam3Chr, dkoszul3]
  have hdKx_sym : ∀ l i j : Fin 3, dK_x l i j = dK_x l j i := fun l i j => by
    simp [dK_x, dExtrinsicK0_x, hdtx_sym l i j, hdt_sym i j]
  -- Helper: contract gam3Inv with (dgam_t) vs K:
  have hK_to_dt : ∀ i j : Fin 3, dgam_t i j = -(2 * N * K i j) := fun i j => by
    simp [K, extrinsicK0]; field_simp [hN]
  -- Check ADM Momentum constraint:
  have hMom : ∀ i : Fin 3, -∑ mu : Fin 4, n mu * G4 mu i.succ =
      admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i := by
    intro i
    have hn_dot : -∑ mu : Fin 4, n mu * G4 mu i.succ = -(G4 0 i.succ / N) := by
      simp only [n, nUnitADM0, sum_fin4_succ]
      rw [Fin.sum_univ_three]
      simp [div_eq_mul_inv, mul_comm]
    have hG_0i : G4 0 i.succ = ricci4 gam4 dgam4 0 i.succ := by
      have hg0i : g4 0 i.succ = 0 := by simp [g4, gADM0]
      simp [G4, einstein4, hg0i]
    rw [hn_dot, hG_0i]
    unfold ricci4
    rw [sum_fin4_succ]
    have hlam0 : dgam4 0 0 0 i.succ - dgam4 i.succ 0 0 0 +
        ∑ sig : Fin 4, gam4 0 0 sig * gam4 sig 0 i.succ -
        ∑ sig : Fin 4, gam4 0 i.succ sig * gam4 sig 0 0 = 0 := by
      rw [hdgam_000j i, hdgam_i000 i]
      have hd0 : (Ntx i * N - Nx i * Nt) / N ^ 2 - (Ntx i * N - Nt * Nx i) / N ^ 2 = 0 := by ring
      rw [sum_fin4_succ, sum_fin4_succ]
      simp only [hgam_000, hgam_00s, hgam_0s0, hgam_0ij, hgam_k00, hgam_k0j]
      have hsym_KN : (∑ s : Fin 3, (Nx s / N) * (-N * ∑ l : Fin 3, gam3Inv s l * K l i)) =
          ∑ s : Fin 3, (-K i s / N) * (N * ∑ l : Fin 3, gam3Inv s l * Nx l) := by
        have h1 : (∑ s : Fin 3, (Nx s / N) * (-N * ∑ l : Fin 3, gam3Inv s l * K l i)) =
            -∑ s : Fin 3, ∑ l : Fin 3, Nx s * gam3Inv s l * K l i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => by field_simp [hN]
        have h2 : (∑ s : Fin 3, (-K i s / N) * (N * ∑ l : Fin 3, gam3Inv s l * Nx l)) =
            -∑ s : Fin 3, ∑ l : Fin 3, Nx s * gam3Inv s l * K l i := by
          conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => by
            rw [hg3Inv_sym s l, hK_sym i s]; field_simp [hN]
        rw [h1, h2]
      linarith [hd0, hsym_KN]
    rw [hlam0, zero_add]
    have hsplit_k : (∑ k : Fin 3, (dgam4 k.succ k.succ 0 i.succ - dgam4 i.succ k.succ 0 k.succ +
          ∑ sig : Fin 4, gam4 k.succ k.succ sig * gam4 sig 0 i.succ -
          ∑ sig : Fin 4, gam4 k.succ i.succ sig * gam4 sig 0 k.succ)) =
        ∑ k : Fin 3,
          ((dgam4 k.succ k.succ 0 i.succ - dgam4 i.succ k.succ 0 k.succ) +
           (gam4 k.succ k.succ 0 * gam4 0 0 i.succ - gam4 k.succ i.succ 0 * gam4 0 0 k.succ) +
           ∑ s : Fin 3, (gam4 k.succ k.succ s.succ * gam4 s.succ 0 i.succ -
             gam4 k.succ i.succ s.succ * gam4 s.succ 0 k.succ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_fin4_succ, sum_fin4_succ]
      simp_rw [Finset.sum_sub_distrib]
      ring
    rw [hsplit_k]
    simp_rw [hdgam_lk0j _ _ _, hgam_k0j, hgam_kj0, hgam_00s, hgam_kij]
    have hdg3_sub : ∀ m : Fin 3, (∑ k : Fin 3, dg3Inv k k m) =
        -(∑ k : Fin 3, ∑ s : Fin 3, (gam3Chr k k s * gam3Inv s m + gam3Chr m k s * gam3Inv k s)) := by
      intro m
      have hx : ∀ k : Fin 3, dg3Inv k k m =
          -(∑ s : Fin 3, (gam3Chr k k s * gam3Inv s m + gam3Chr m k s * gam3Inv k s)) := by
        intro k
        have h0 := covDeriv_gInv3_zero hg3_sym hg3Inv_sym hinv3 hdx_sym k k m
        change dg3Inv k k m + ∑ s : Fin 3, gam3Chr k k s * gam3Inv s m +
          ∑ s : Fin 3, gam3Chr m k s * gam3Inv k s = 0 at h0
        rw [add_assoc, ← Finset.sum_add_distrib] at h0
        linarith
      simp_rw [hx, Finset.sum_neg_distrib]
    have hdiv_step : -(∑ k : Fin 3,
          ((-(Nx k * ∑ m : Fin 3, gam3Inv k m * K m i +
              N * ∑ m : Fin 3, (dg3Inv k k m * K m i + gam3Inv k m * dK_x k m i)) -
            -(Nx i * ∑ m : Fin 3, gam3Inv k m * K m k +
              N * ∑ m : Fin 3, (dg3Inv i k m * K m k + gam3Inv k m * dK_x i m k))) +
           ((-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nx i / N) -
            (-N * ∑ l : Fin 3, gam3Inv k l * K l i) * (Nx k / N)) +
           ∑ s : Fin 3, (gam3Chr k k s * (-N * ∑ l : Fin 3, gam3Inv s l * K l i) -
             gam3Chr k i s * (-N * ∑ l : Fin 3, gam3Inv s l * K l k)))) / N =
        admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i := by
      have hNx_cancel : ∀ k : Fin 3,
          -(Nx k * ∑ m : Fin 3, gam3Inv k m * K m i) +
            Nx i * ∑ m : Fin 3, gam3Inv k m * K m k +
            ((-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nx i / N) -
             (-N * ∑ l : Fin 3, gam3Inv k l * K l i) * (Nx k / N)) = 0 := by
        intro k
        field_simp [hN]
        ring
      have hbody : (∑ k : Fin 3,
            ((-(Nx k * ∑ m : Fin 3, gam3Inv k m * K m i +
                N * ∑ m : Fin 3, (dg3Inv k k m * K m i + gam3Inv k m * dK_x k m i)) -
              -(Nx i * ∑ m : Fin 3, gam3Inv k m * K m k +
                N * ∑ m : Fin 3, (dg3Inv i k m * K m k + gam3Inv k m * dK_x i m k))) +
             ((-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nx i / N) -
              (-N * ∑ l : Fin 3, gam3Inv k l * K l i) * (Nx k / N)) +
             ∑ s : Fin 3, (gam3Chr k k s * (-N * ∑ l : Fin 3, gam3Inv s l * K l i) -
               gam3Chr k i s * (-N * ∑ l : Fin 3, gam3Inv s l * K l k)))) =
          -N * admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i := by
        have h1 : ∀ k : Fin 3,
            ((-(Nx k * ∑ m : Fin 3, gam3Inv k m * K m i +
                N * ∑ m : Fin 3, (dg3Inv k k m * K m i + gam3Inv k m * dK_x k m i)) -
              -(Nx i * ∑ m : Fin 3, gam3Inv k m * K m k +
                N * ∑ m : Fin 3, (dg3Inv i k m * K m k + gam3Inv k m * dK_x i m k))) +
             ((-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nx i / N) -
              (-N * ∑ l : Fin 3, gam3Inv k l * K l i) * (Nx k / N)) +
             ∑ s : Fin 3, (gam3Chr k k s * (-N * ∑ l : Fin 3, gam3Inv s l * K l i) -
               gam3Chr k i s * (-N * ∑ l : Fin 3, gam3Inv s l * K l k))) =
            -N * (∑ m : Fin 3, (dg3Inv k k m * K m i + gam3Inv k m * dK_x k m i) -
              ∑ m : Fin 3, (dg3Inv i k m * K m k + gam3Inv k m * dK_x i m k) +
              ∑ s : Fin 3, (gam3Chr k k s * ∑ l : Fin 3, gam3Inv s l * K l i -
                gam3Chr k i s * ∑ l : Fin 3, gam3Inv s l * K l k)) := by
          intro k
          have hc := hNx_cancel k
          have hs_eq : (∑ s : Fin 3, (gam3Chr k k s * (-N * ∑ l : Fin 3, gam3Inv s l * K l i) -
                gam3Chr k i s * (-N * ∑ l : Fin 3, gam3Inv s l * K l k))) =
              -(N * ∑ s : Fin 3, (gam3Chr k k s * ∑ l : Fin 3, gam3Inv s l * K l i -
                gam3Chr k i s * ∑ l : Fin 3, gam3Inv s l * K l k)) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
          rw [hs_eq]
          linarith [hc]
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hd_swap : (∑ k : Fin 3, ∑ m : Fin 3, dg3Inv k k m * K m i) =
            -(∑ k : Fin 3, ∑ s : Fin 3, gam3Chr k k s * ∑ l : Fin 3, gam3Inv s l * K l i) -
              ∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * ∑ s : Fin 3, gam3Chr s k m * K s i := by
          rw [Finset.sum_comm]
          have hsub : ∀ m : Fin 3, (∑ k : Fin 3, dg3Inv k k m * K m i) =
              -(∑ k : Fin 3, ∑ s : Fin 3, gam3Chr k k s * gam3Inv s m * K m i) -
                ∑ k : Fin 3, ∑ s : Fin 3, gam3Chr m k s * gam3Inv k s * K m i := by
            intro m
            rw [← Finset.sum_mul, hdg3_sub m, neg_mul, Finset.sum_mul]
            simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, neg_add, ← sub_eq_add_neg]
          simp_rw [hsub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_neg_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by rw [hg3Inv_sym k m, hg3c_sym s k m]; ring
        have hcross2 : (∑ k : Fin 3, ∑ s : Fin 3, gam3Chr k i s * ∑ l : Fin 3, gam3Inv s l * K l k) =
            ∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * ∑ s : Fin 3, gam3Chr s k i * K m s := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hg3c_sym k i s]; ring
        unfold admMomDiv
        have hcongr_k : (∑ j : Fin 3, ∑ l : Fin 3, gam3Inv j l *
              (dK_x j l i - ∑ s : Fin 3, (gam3Chr s j l * K s i + gam3Chr s j i * K l s))) =
            (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * dK_x k m i) -
            (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * ∑ s : Fin 3, gam3Chr s k m * K s i) -
            (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * ∑ s : Fin 3, gam3Chr s k i * K m s) := by
          simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          ring
        have hswap_i1 : (∑ k : Fin 3, ∑ m : Fin 3, dg3Inv i k m * K m k) =
            ∑ a : Fin 3, ∑ b : Fin 3, dg3Inv i a b * K a b :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by rw [hK_sym m k]
        have hswap_i2 : (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * dK_x i m k) =
            ∑ a : Fin 3, ∑ b : Fin 3, gam3Inv a b * dK_x i a b :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by rw [hdKx_sym i m k]
        have hsplit_i : (∑ a : Fin 3, ∑ b : Fin 3, (dg3Inv i a b * K a b + gam3Inv a b * dK_x i a b)) =
            (∑ a : Fin 3, ∑ b : Fin 3, dg3Inv i a b * K a b) +
              ∑ a : Fin 3, ∑ b : Fin 3, gam3Inv a b * dK_x i a b := by
          simp only [Fin.sum_univ_three]; ring
        rw [hcongr_k, hswap_i1, hswap_i2, hsplit_i, hd_swap, hcross2]
        ring
      rw [hbody, neg_mul, neg_neg, mul_div_cancel_left₀ _ hN]
    simpa only [← neg_div] using hdiv_step
  -- Now prove Hamiltonian constraint `2 * sum n mu * n nu * G4 mu nu = Rsc3 + Ktr^2 - Ksq`:
  have hHam : 2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
      Rsc3 + admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K := by
    have hn_dot : 2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
        2 * G4 0 0 / N ^ 2 := by
      simp only [n, nUnitADM0, sum_fin4_succ, Fin.sum_univ_three]
      simp [div_eq_mul_inv]
      ring
    have hG_00 : 2 * G4 0 0 / N ^ 2 =
        ricci4 gam4 dgam4 0 0 / N ^ 2 + ∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * ricci4 gam4 dgam4 i.succ j.succ := by
      have hRsc : ricciScalar4 g4Inv (ricci4 gam4 dgam4) =
          -(ricci4 gam4 dgam4 0 0) / N ^ 2 +
            ∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * ricci4 gam4 dgam4 i.succ j.succ := by
        unfold ricciScalar4
        rw [sum_fin4_succ]
        have hz0 : (∑ b : Fin 4, g4Inv 0 b * ricci4 gam4 dgam4 0 b) = -(ricci4 gam4 dgam4 0 0) / N ^ 2 := by
          rw [sum_fin4_succ]
          simp [g4Inv, gADM0Inv]; ring
        have hzs : (∑ i : Fin 3, ∑ b : Fin 4, g4Inv i.succ b * ricci4 gam4 dgam4 i.succ b) =
            ∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * ricci4 gam4 dgam4 i.succ j.succ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_fin4_succ]
          simp [g4Inv, gADM0Inv]
        rw [hz0, hzs]
      have hg00 : g4 0 0 = -(N ^ 2) := by simp [g4, gADM0]
      simp only [G4, einstein4, hg00, hRsc]
      field_simp [hN]
      ring
    rw [hn_dot, hG_00]
    -- Split ricci4 gam4 dgam4 0 0:
    have hR00 : ricci4 gam4 dgam4 0 0 / N ^ 2 =
        (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * Nxx k m / N) +
        (∑ k : Fin 3, ∑ m : Fin 3, dg3Inv k k m * Nx m / N) -
        (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * dgam_tt k m / (2 * N ^ 2)) +
        admKSq gam3Inv K +
        (∑ k : Fin 3, ∑ s : Fin 3, ∑ m : Fin 3, gam3Chr k k s * gam3Inv s m * Nx m / N) -
        Nt * admKTrace gam3Inv K / N ^ 2 := by
      unfold ricci4
      rw [sum_fin4_succ]
      have hlam0 : dgam4 0 0 0 0 - dgam4 0 0 0 0 +
          ∑ sig : Fin 4, gam4 0 0 sig * gam4 sig 0 0 -
          ∑ sig : Fin 4, gam4 0 0 sig * gam4 sig 0 0 = 0 := by ring
      rw [hlam0, zero_add]
      have hk_split : (∑ k : Fin 3, (dgam4 k.succ k.succ 0 0 - dgam4 0 k.succ 0 k.succ +
            ∑ sig : Fin 4, gam4 k.succ k.succ sig * gam4 sig 0 0 -
            ∑ sig : Fin 4, gam4 k.succ 0 sig * gam4 sig 0 k.succ)) =
          ∑ k : Fin 3,
            (dgam4 k.succ k.succ 0 0 - dgam4 0 k.succ 0 k.succ +
             (gam4 k.succ k.succ 0 * gam4 0 0 0 - gam4 k.succ 0 0 * gam4 0 0 k.succ) +
             ∑ s : Fin 3, (gam4 k.succ k.succ s.succ * gam4 s.succ 0 0 -
               gam4 k.succ 0 s.succ * gam4 s.succ 0 k.succ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sum_fin4_succ, sum_fin4_succ]
        simp_rw [Finset.sum_sub_distrib]
        ring
      rw [hk_split]
      simp_rw [hdgam_kk00, hdgam_0k0k, hgam_k00, hgam_k0j, hgam_kj0, hgam_000, hgam_00s, hgam_kij]
      have hsum_Ksq : (∑ k : Fin 3,
            (-((1 / 2 : ℝ) * ∑ m : Fin 3,
                (-(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv k a * dgam_t a b * gam3Inv b m) * dgam_t m k)) -
              ∑ s : Fin 3, (-N * ∑ l : Fin 3, gam3Inv k l * K l s) *
                (-N * ∑ l : Fin 3, gam3Inv s l * K l k))) / N ^ 2 =
          admKSq gam3Inv K := by
        have ht1 : (∑ k : Fin 3, -((1 / 2 : ℝ) * ∑ m : Fin 3,
              (-(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv k a * dgam_t a b * gam3Inv b m) * dgam_t m k))) =
            2 * N ^ 2 * admKSq gam3Inv K := by
          unfold admKSq
          have hk_el : ∀ k : Fin 3,
              -((1 / 2 : ℝ) * ∑ m : Fin 3,
                (-(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv k a * dgam_t a b * gam3Inv b m) * dgam_t m k)) =
              ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k) := by
            intro k
            rw [← neg_mul, Finset.mul_sum]
            simp only [hK_to_dt, neg_mul, mul_neg, neg_neg, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => ?_
            rw [hg3Inv_sym k a]; ring
          simp_rw [hk_el]
          rw [Finset.sum_comm]
          have h1 : (∑ m : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k)) =
              2 * N ^ 2 * ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
                gam3Inv a k * gam3Inv b m * K a b * K m k := by
            have hm1 : (∑ m : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                  2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k)) =
                ∑ a : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
                  2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k) := by
              calc (∑ m : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                      2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k))
                  = ∑ m : Fin 3, ∑ a : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
                      2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
                      2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k) := Finset.sum_comm
            rw [hm1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hm2 : (∑ m : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
                  2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k)) =
                ∑ b : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
                  2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k) := by
              calc (∑ m : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
                      2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k))
                  = ∑ m : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3,
                      2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ b : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
                      2 * N ^ 2 * (gam3Inv a k * gam3Inv b m * K a b * K m k) := Finset.sum_comm
            rw [hm2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [hK_sym q p]
        have ht2 : (∑ k : Fin 3, ∑ s : Fin 3,
              (-N * ∑ l : Fin 3, gam3Inv k l * K l s) *
              (-N * ∑ l : Fin 3, gam3Inv s l * K l k)) =
            N ^ 2 * admKSq gam3Inv K := by
          unfold admKSq
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          calc (∑ s : Fin 3, ∑ l_1 : Fin 3, ∑ l : Fin 3,
                  -N * (gam3Inv i l * K l s) * (-N * (gam3Inv s l_1 * K l_1 i)))
              = ∑ s : Fin 3, ∑ l : Fin 3, ∑ l_1 : Fin 3,
                  -N * (gam3Inv i l * K l s) * (-N * (gam3Inv s l_1 * K l_1 i)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l : Fin 3, ∑ s : Fin 3, ∑ l_1 : Fin 3,
                  -N * (gam3Inv i l * K l s) * (-N * (gam3Inv s l_1 * K l_1 i)) :=
                Finset.sum_comm
            _ = ∑ l : Fin 3, ∑ l_1 : Fin 3, ∑ s : Fin 3,
                  -N * (gam3Inv i l * K l s) * (-N * (gam3Inv s l_1 * K l_1 i)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l_1 : Fin 3, ∑ l : Fin 3, ∑ s : Fin 3,
                  -N * (gam3Inv i l * K l s) * (-N * (gam3Inv s l_1 * K l_1 i)) :=
                Finset.sum_comm
            _ = ∑ x : Fin 3, ∑ x_1 : Fin 3, ∑ i_1 : Fin 3,
                  N ^ 2 * (gam3Inv i x_1 * gam3Inv x i_1 * K i x * K x_1 i_1) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x_1 _ =>
                  Finset.sum_congr rfl fun i_1 _ => ?_
                rw [hg3Inv_sym i_1 x, hK_sym x i]; ring
        have htot : (∑ k : Fin 3, (-((1 / 2 : ℝ) * ∑ m : Fin 3,
                (-(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv k a * dgam_t a b * gam3Inv b m) * dgam_t m k)) -
              ∑ s : Fin 3, (-N * ∑ l : Fin 3, gam3Inv k l * K l s) *
                (-N * ∑ l : Fin 3, gam3Inv s l * K l k))) =
            2 * N ^ 2 * admKSq gam3Inv K - N ^ 2 * admKSq gam3Inv K := by
          simp_rw [Finset.sum_sub_distrib]
          rw [ht1, ht2]
        rw [htot]
        field_simp [hN]; ring
      have hNx_sq : (∑ k : Fin 3, (Nx k * (∑ m : Fin 3, gam3Inv k m * Nx m) -
            (N * ∑ l : Fin 3, gam3Inv k l * Nx l) * (Nx k / N))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        field_simp [hN]; ring
      have hNt_K : (∑ k : Fin 3, (-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nt / N)) / N ^ 2 =
          -(Nt * admKTrace gam3Inv K / N ^ 2) := by
        unfold admKTrace
        have hs : (∑ k : Fin 3, (-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nt / N)) =
            -(Nt * ∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * K i j) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hK_sym l k]; field_simp [hN]
        rw [hs]
        ring
      have hdiv_all :
          (∑ k : Fin 3,
            (Nx k * ∑ m : Fin 3, gam3Inv k m * Nx m +
             N * ∑ m : Fin 3, (dg3Inv k k m * Nx m + gam3Inv k m * Nxx k m) -
             (1 / 2 : ℝ) * ∑ m : Fin 3,
               (-(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv k a * dgam_t a b * gam3Inv b m) * dgam_t m k +
                 gam3Inv k m * dgam_tt k m) +
             ((-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nt / N) -
              (N * ∑ l : Fin 3, gam3Inv k l * Nx l) * (Nx k / N)) +
             ∑ s : Fin 3, (gam3Chr k k s * (N * ∑ l : Fin 3, gam3Inv s l * Nx l) -
               (-N * ∑ l : Fin 3, gam3Inv k l * K l s) * (-N * ∑ l : Fin 3, gam3Inv s l * K l k)))) / N ^ 2 =
          (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * Nxx k m / N) +
          (∑ k : Fin 3, ∑ m : Fin 3, dg3Inv k k m * Nx m / N) -
          (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * dgam_tt k m / (2 * N ^ 2)) +
          admKSq gam3Inv K +
          (∑ k : Fin 3, ∑ s : Fin 3, ∑ m : Fin 3, gam3Chr k k s * gam3Inv s m * Nx m / N) -
          Nt * admKTrace gam3Inv K / N ^ 2 := by
        have hsplit : (∑ k : Fin 3,
              (Nx k * ∑ m : Fin 3, gam3Inv k m * Nx m +
               N * ∑ m : Fin 3, (dg3Inv k k m * Nx m + gam3Inv k m * Nxx k m) -
               (1 / 2 : ℝ) * ∑ m : Fin 3,
                 (-(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv k a * dgam_t a b * gam3Inv b m) * dgam_t m k +
                   gam3Inv k m * dgam_tt k m) +
               ((-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nt / N) -
                (N * ∑ l : Fin 3, gam3Inv k l * Nx l) * (Nx k / N)) +
               ∑ s : Fin 3, (gam3Chr k k s * (N * ∑ l : Fin 3, gam3Inv s l * Nx l) -
                 (-N * ∑ l : Fin 3, gam3Inv k l * K l s) * (-N * ∑ l : Fin 3, gam3Inv s l * K l k)))) =
            (∑ k : Fin 3, (Nx k * ∑ m : Fin 3, gam3Inv k m * Nx m -
              (N * ∑ l : Fin 3, gam3Inv k l * Nx l) * (Nx k / N))) +
            (∑ k : Fin 3, N * ∑ m : Fin 3, gam3Inv k m * Nxx k m) +
            (∑ k : Fin 3, N * ∑ m : Fin 3, dg3Inv k k m * Nx m) -
            (∑ k : Fin 3, (1 / 2 : ℝ) * ∑ m : Fin 3, gam3Inv k m * dgam_tt k m) +
            (∑ k : Fin 3, (-((1 / 2 : ℝ) * ∑ m : Fin 3,
                (-(∑ a : Fin 3, ∑ b : Fin 3, gam3Inv k a * dgam_t a b * gam3Inv b m) * dgam_t m k)) -
              ∑ s : Fin 3, (-N * ∑ l : Fin 3, gam3Inv k l * K l s) *
                (-N * ∑ l : Fin 3, gam3Inv s l * K l k))) +
            (∑ k : Fin 3, ∑ s : Fin 3, gam3Chr k k s * (N * ∑ l : Fin 3, gam3Inv s l * Nx l)) +
            (∑ k : Fin 3, (-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (Nt / N)) := by
          simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_neg_distrib]
          ring
        rw [hsplit, hNx_sq, zero_add]
        simp only [add_div, sub_div]
        have h1 : (∑ k : Fin 3, N * ∑ m : Fin 3, gam3Inv k m * Nxx k m) / N ^ 2 =
            ∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * Nxx k m / N := by
          simp only [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
          rw [div_eq_div_iff (pow_ne_zero 2 hN) hN]; ring
        have h2 : (∑ k : Fin 3, N * ∑ m : Fin 3, dg3Inv k k m * Nx m) / N ^ 2 =
            ∑ k : Fin 3, ∑ m : Fin 3, dg3Inv k k m * Nx m / N := by
          simp only [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
          rw [div_eq_div_iff (pow_ne_zero 2 hN) hN]; ring
        have h3 : (∑ k : Fin 3, (1 / 2 : ℝ) * ∑ m : Fin 3, gam3Inv k m * dgam_tt k m) / N ^ 2 =
            ∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * dgam_tt k m / (2 * N ^ 2) := by
          simp only [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
        have h4 : (∑ k : Fin 3, ∑ s : Fin 3, gam3Chr k k s * (N * ∑ l : Fin 3, gam3Inv s l * Nx l)) / N ^ 2 =
            ∑ k : Fin 3, ∑ s : Fin 3, ∑ m : Fin 3, gam3Chr k k s * gam3Inv s m * Nx m / N := by
          simp only [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun m _ => ?_
          rw [div_eq_div_iff (pow_ne_zero 2 hN) hN]; ring
        rw [h1, h2, h3, hsum_Ksq, h4, hNt_K]
        ring
      exact hdiv_all
    -- Split ∑ i j, gam3Inv i j * ricci4 i.succ j.succ:
    have hRij : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * ricci4 gam4 dgam4 i.succ j.succ) =
        Rsc3 + admKTrace gam3Inv K ^ 2 - 2 * admKSq gam3Inv K +
        (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * dgam_tt k m / (2 * N ^ 2)) -
        (∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * Nxx k m / N) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 3, gam3Inv i j * gam3Chr s j i * Nx s / N) +
        Nt * admKTrace gam3Inv K / N ^ 2 := by
      have hterm : ∀ i j : Fin 3, ricci4 gam4 dgam4 i.succ j.succ =
          ricci3 gam3Chr dgam3Chr i j +
          (admKTrace gam3Inv K * K i j - 2 * ∑ s : Fin 3, (K i s * ∑ m : Fin 3, gam3Inv s m * K m j)) +
          dgam_tt i j / (2 * N ^ 2) - Nxx j i / N - Nt * dgam_t i j / N ^ 3 +
          (∑ s : Fin 3, gam3Chr s j i * Nx s) / N -
          (Nt * K i j / N ^ 2) := by
        intro i j
        unfold ricci4
        rw [sum_fin4_succ]
        have hlam0 : dgam4 0 0 i.succ j.succ - dgam4 j.succ 0 i.succ 0 +
            ∑ sig : Fin 4, gam4 0 0 sig * gam4 sig i.succ j.succ -
            ∑ sig : Fin 4, gam4 0 j.succ sig * gam4 sig i.succ 0 =
            dgam_tt i j / (2 * N ^ 2) - Nt * dgam_t i j / N ^ 3 -
              (Nxx j i * N - Nx i * Nx j) / N ^ 2 +
              ((Nt / N) * (-K i j / N) + ∑ s : Fin 3, (Nx s / N) * gam3Chr s i j) -
              ((Nx j / N) * (Nx i / N) + ∑ s : Fin 3, (-K j s / N) * (-N * ∑ m : Fin 3, gam3Inv s m * K m i)) := by
          rw [hdgam_00ij i j, hdgam_i0j0 j i, sum_fin4_succ, sum_fin4_succ]
          simp only [hgam_000, hgam_00s, hgam_0s0, hgam_0ij, hgam_kj0, hgam_kij]
        have hlamk : (∑ k : Fin 3, (dgam4 k.succ k.succ i.succ j.succ - dgam4 j.succ k.succ i.succ k.succ +
              ∑ sig : Fin 4, gam4 k.succ k.succ sig * gam4 sig i.succ j.succ -
              ∑ sig : Fin 4, gam4 k.succ j.succ sig * gam4 sig i.succ k.succ)) =
            ricci3 gam3Chr dgam3Chr i j +
            ∑ k : Fin 3, (gam4 k.succ k.succ 0 * gam4 0 i.succ j.succ -
              gam4 k.succ j.succ 0 * gam4 0 i.succ k.succ) := by
          unfold ricci3
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hdgam_mkij k k i j, hdgam_mkij j k i k, sum_fin4_succ, sum_fin4_succ]
          simp only [hgam_kij]
          ring
        have hlamk_s0 : (∑ k : Fin 3, (gam4 k.succ k.succ 0 * gam4 0 i.succ j.succ -
              gam4 k.succ j.succ 0 * gam4 0 i.succ k.succ)) =
            admKTrace gam3Inv K * K i j -
              ∑ s : Fin 3, (K i s * ∑ m : Fin 3, gam3Inv s m * K m j) := by
          simp_rw [hgam_kj0, hgam_0ij]
          have h1 : (∑ k : Fin 3, (-N * ∑ l : Fin 3, gam3Inv k l * K l k) * (-K i j / N)) =
              admKTrace gam3Inv K * K i j := by
            unfold admKTrace
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hK_sym l k]; field_simp [hN]
          have h2 : (∑ k : Fin 3, (-N * ∑ m : Fin 3, gam3Inv k m * K m j) * (-K i k / N)) =
              ∑ s : Fin 3, K i s * ∑ m : Fin 3, gam3Inv s m * K m j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            field_simp [hN]
          rw [Finset.sum_sub_distrib, h1, h2]
        rw [hlam0, hlamk, hlamk_s0]
        have hK_pair : (∑ s : Fin 3, (-K j s / N) * (-N * ∑ m : Fin 3, gam3Inv s m * K m i)) =
            ∑ s : Fin 3, K i s * ∑ m : Fin 3, gam3Inv s m * K m j := by
          have h1 : (∑ s : Fin 3, (-K j s / N) * (-N * ∑ m : Fin 3, gam3Inv s m * K m i)) =
              ∑ s : Fin 3, ∑ m : Fin 3, K j s * gam3Inv s m * K m i := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by field_simp [hN]
          have h2 : (∑ s : Fin 3, K i s * ∑ m : Fin 3, gam3Inv s m * K m j) =
              ∑ s : Fin 3, ∑ m : Fin 3, K j s * gam3Inv s m * K m i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hg3Inv_sym m s, hK_sym i m, hK_sym j s]; ring
          rw [h1, h2]
        have hchr_pair : (∑ s : Fin 3, (Nx s / N) * gam3Chr s i j) =
            (∑ s : Fin 3, gam3Chr s j i * Nx s) / N := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => by rw [hg3c_sym s i j]; ring
        rw [hK_pair, hchr_pair]
        field_simp [hN]
        ring
      simp_rw [hterm]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hR3 : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * ricci3 gam3Chr dgam3Chr i j) = Rsc3 := rfl
      have hKtr2 : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * (admKTrace gam3Inv K * K i j)) =
          admKTrace gam3Inv K ^ 2 := by
        unfold admKTrace
        have hs : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * ((∑ a : Fin 3, ∑ b : Fin 3, gam3Inv a b * K a b) * K i j)) =
            (∑ a : Fin 3, ∑ b : Fin 3, gam3Inv a b * K a b) * ∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * K i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hs, sq]
      have hKsq2 : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j *
            (2 * ∑ s : Fin 3, K i s * ∑ m : Fin 3, gam3Inv s m * K m j)) =
          2 * admKSq gam3Inv K := by
        unfold admKSq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        have hs : (∑ j : Fin 3, gam3Inv i j * (2 * ∑ s : Fin 3, K i s * ∑ m : Fin 3, gam3Inv s m * K m j)) =
            ∑ j : Fin 3, ∑ s : Fin 3, ∑ m : Fin 3,
              2 * (gam3Inv i j * K i s * gam3Inv s m * K m j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => by ring
        rw [hs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hK_sym m s]; ring
      have hdtt : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * (dgam_tt i j / (2 * N ^ 2))) =
          ∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * dgam_tt k m / (2 * N ^ 2) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hNxx_s : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * (Nxx j i / N)) =
          ∑ k : Fin 3, ∑ m : Fin 3, gam3Inv k m * Nxx k m / N := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [hg3Inv_sym j i]; ring
      have hNt_tr : -(∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * (Nt * dgam_t i j / N ^ 3)) -
            (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * (Nt * K i j / N ^ 2)) =
          Nt * admKTrace gam3Inv K / N ^ 2 := by
        have ht : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * (Nt * dgam_t i j / N ^ 3)) =
            -(2 * ∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * (Nt * K i j / N ^ 2)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hK_to_dt i j]; field_simp [hN]
        have hk : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * (Nt * K i j / N ^ 2)) =
            Nt * admKTrace gam3Inv K / N ^ 2 := by
          unfold admKTrace
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hchr_x : (∑ i : Fin 3, ∑ j : Fin 3, gam3Inv i j * ((∑ s : Fin 3, gam3Chr s j i * Nx s) / N)) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 3, gam3Inv i j * gam3Chr s j i * Nx s / N := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hR3, hKtr2, hKsq2, hdtt, hNxx_s, hchr_x]
      linarith [hNt_tr]
    -- Finally, cancel dg3Inv k k m * Nx m with (gam3Chr k k s * gam3Inv s m + gam3Chr m k s * gam3Inv k s) * Nx m:
    have hdg3_cancel :
        (∑ k : Fin 3, ∑ m : Fin 3, dg3Inv k k m * Nx m / N) +
        (∑ k : Fin 3, ∑ s : Fin 3, ∑ m : Fin 3, gam3Chr k k s * gam3Inv s m * Nx m / N) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 3, gam3Inv i j * gam3Chr s j i * Nx s / N) = 0 := by
      have hx : ∀ m : Fin 3, (∑ k : Fin 3, dg3Inv k k m * Nx m / N) =
          -(∑ k : Fin 3, ∑ s : Fin 3, gam3Chr k k s * gam3Inv s m * Nx m / N) -
            ∑ k : Fin 3, ∑ s : Fin 3, gam3Chr m k s * gam3Inv k s * Nx m / N := by
        intro m
        have h0 : ∑ k : Fin 3, dg3Inv k k m =
            -(∑ k : Fin 3, ∑ s : Fin 3, (gam3Chr k k s * gam3Inv s m + gam3Chr m k s * gam3Inv k s)) := by
          have hk : ∀ k : Fin 3, dg3Inv k k m =
              -(∑ s : Fin 3, (gam3Chr k k s * gam3Inv s m + gam3Chr m k s * gam3Inv k s)) := by
            intro k
            have hh := covDeriv_gInv3_zero hg3_sym hg3Inv_sym hinv3 hdx_sym k k m
            change dg3Inv k k m + ∑ s : Fin 3, gam3Chr k k s * gam3Inv s m +
              ∑ s : Fin 3, gam3Chr m k s * gam3Inv k s = 0 at hh
            rw [add_assoc, ← Finset.sum_add_distrib] at hh
            linarith
          simp_rw [hk, Finset.sum_neg_distrib]
        rw [← Finset.sum_div, ← Finset.sum_mul, h0, neg_mul, neg_div, Finset.sum_mul, Finset.sum_div]
        have hk2 : (∑ k : Fin 3, (∑ s : Fin 3, (gam3Chr k k s * gam3Inv s m +
              gam3Chr m k s * gam3Inv k s)) * Nx m / N) =
            (∑ k : Fin 3, ∑ s : Fin 3, gam3Chr k k s * gam3Inv s m * Nx m / N) +
              ∑ k : Fin 3, ∑ s : Fin 3, gam3Chr m k s * gam3Inv k s * Nx m / N := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hk2]
        ring
      have hs1 : (∑ k : Fin 3, ∑ m : Fin 3, dg3Inv k k m * Nx m / N) =
          -(∑ k : Fin 3, ∑ s : Fin 3, ∑ m : Fin 3, gam3Chr k k s * gam3Inv s m * Nx m / N) -
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 3, gam3Inv i j * gam3Chr s j i * Nx s / N := by
        rw [Finset.sum_comm]
        simp_rw [hx, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_neg_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hg3c_sym s k m]; ring
      linarith
    rw [hR00, hRij]
    linarith [hdg3_cancel]
  exact ⟨hmul4, hHam, hMom⟩

/-- Spatial `3`-metric `diag(e^{2 beta}, r^2, r^2 sin^2 theta)` of time-dependent spherical `gSphTD4`. -/
noncomputable def gamSph3 (e2b r θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![e2b, r ^ 2, r ^ 2 * Real.sin θ ^ 2]

/-- Inverse spatial `3`-metric `diag(e^{-2 beta}, r^{-2}, (r^2 sin^2 theta)^{-1})`. -/
noncomputable def gamSph3Inv (e2b r θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(e2b)⁻¹, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹]

/-- Extrinsic curvature `K_{ij}` of Painleve-Gullstrand constant-`T` flat slices (`beta^R = v(R)`):
`K_{RR} = v'(R)`, `K_{theta theta} = R v(R)`, `K_{phi phi} = R v(R) sin^2 theta`. -/
noncomputable def admPG_K (G M R θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![vpPG G M R, R * vPG G M R, R * vPG G M R * Real.sin θ ^ 2]

/-- Future-directed unit normal `n^mu = (1, -v(R), 0, 0)` to Painleve-Gullstrand constant-`T` slices. -/
noncomputable def admPG_nUnit (G M R : ℝ) : Fin 4 → ℝ :=
  ![1, -(vPG G M R), 0, 0]

private lemma diagonal3_symm (v : Fin 3 → ℝ) (i j : Fin 3) :
    Matrix.diagonal v i j = Matrix.diagonal v j i := by
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

private lemma admKTrace_diagonal (d1 d2 : Fin 3 → ℝ) :
    admKTrace (Matrix.diagonal d1) (Matrix.diagonal d2) = ∑ i : Fin 3, d1 i * d2 i := by
  unfold admKTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma admKSq_diagonal (d1 d2 : Fin 3 → ℝ) :
    admKSq (Matrix.diagonal d1) (Matrix.diagonal d2) = ∑ i : Fin 3, (d1 i * d2 i) ^ 2 := by
  unfold admKSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro q _ hqi; simp [Matrix.diagonal_apply_ne _ hqi.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro p _ hpi; simp [Matrix.diagonal_apply_ne _ hpi.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma fin4_cases_1 {X : Sort*} (z : X) (s : Fin 3 → X) :
    Fin.cases (motive := fun _ => X) z s 1 = s 0 := rfl
private lemma fin4_cases_2 {X : Sort*} (z : X) (s : Fin 3 → X) :
    Fin.cases (motive := fun _ => X) z s 2 = s 1 := rfl
private lemma fin4_cases_3 {X : Sort*} (z : X) (s : Fin 3 → X) :
    Fin.cases (motive := fun _ => X) z s 3 = s 2 := rfl

private lemma hd2g4_adm_sph_p0 (α β a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (hN2 : Real.exp α ^ 2 = Real.exp (2 * α)) :
    let e2a := Real.exp (2 * α)
    let e2b := Real.exp (2 * β)
    let N := Real.exp α
    let Nt := a_t * N
    let Ntt := (att + a_t ^ 2) * N
    let Nx : Fin 3 → ℝ := ![ar * N, 0, 0]
    let Ntx : Fin 3 → ℝ := ![(atr + a_t * ar) * N, 0, 0]
    let Nxx : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(arr + ar ^ 2) * N, 0, 0]
    let dgam_t : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2 * bt * e2b, 0, 0]
    let dgam_tt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 * btt + 4 * bt ^ 2) * e2b, 0, 0]
    let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![2 * br * e2b, 2 * r, 2 * r * Real.sin θ ^ 2]
      | 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * Real.sin θ * Real.cos θ]
      | 2 => 0
    let dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![(2 * btr + 4 * bt * br) * e2b, 0, 0]
      | _ => 0
    let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q =>
      match p, q with
      | 0, 0 => Matrix.diagonal ![(2 * brr + 4 * br ^ 2) * e2b, 2, 2 * Real.sin θ ^ 2]
      | 0, 1 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 0 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
      | _, _ => 0
    d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx 0 =
      d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 0 := by
  intro e2a e2b N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx
  have hN_sq1 : ∀ c : ℝ, (c * Real.exp α) ^ 2 = c ^ 2 * Real.exp (2 * α) :=
    fun c => by rw [mul_pow, hN2]
  have hN_sq2 : ∀ c : ℝ, Real.exp α * (c * Real.exp α) = c * Real.exp (2 * α) :=
    fun c => by calc Real.exp α * (c * Real.exp α) = c * Real.exp α ^ 2 := by ring
      _ = c * Real.exp (2 * α) := by rw [hN2]
  have hN_mul : ∀ c d : ℝ, c * Real.exp α * (d * Real.exp α) = c * d * Real.exp (2 * α) :=
    fun c d => by calc c * Real.exp α * (d * Real.exp α) = c * d * Real.exp α ^ 2 := by ring
      _ = c * d * Real.exp (2 * α) := by rw [hN2]
  funext q
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
    rw [hN_sq1, hN_sq2]; ring
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_1]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
    rw [hN_mul, hN_sq2]; ring
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_2]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_3]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]

private lemma hd2g4_adm_sph_p1 (α β a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (hN2 : Real.exp α ^ 2 = Real.exp (2 * α)) :
    let e2a := Real.exp (2 * α)
    let e2b := Real.exp (2 * β)
    let N := Real.exp α
    let Nt := a_t * N
    let Ntt := (att + a_t ^ 2) * N
    let Nx : Fin 3 → ℝ := ![ar * N, 0, 0]
    let Ntx : Fin 3 → ℝ := ![(atr + a_t * ar) * N, 0, 0]
    let Nxx : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(arr + ar ^ 2) * N, 0, 0]
    let dgam_t : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2 * bt * e2b, 0, 0]
    let dgam_tt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 * btt + 4 * bt ^ 2) * e2b, 0, 0]
    let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![2 * br * e2b, 2 * r, 2 * r * Real.sin θ ^ 2]
      | 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * Real.sin θ * Real.cos θ]
      | 2 => 0
    let dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![(2 * btr + 4 * bt * br) * e2b, 0, 0]
      | _ => 0
    let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q =>
      match p, q with
      | 0, 0 => Matrix.diagonal ![(2 * brr + 4 * br ^ 2) * e2b, 2, 2 * Real.sin θ ^ 2]
      | 0, 1 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 0 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
      | _, _ => 0
    d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx 1 =
      d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 1 := by
  intro e2a e2b N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx
  have hN_sq1 : ∀ c : ℝ, (c * Real.exp α) ^ 2 = c ^ 2 * Real.exp (2 * α) :=
    fun c => by rw [mul_pow, hN2]
  have hN_sq2 : ∀ c : ℝ, Real.exp α * (c * Real.exp α) = c * Real.exp (2 * α) :=
    fun c => by calc Real.exp α * (c * Real.exp α) = c * Real.exp α ^ 2 := by ring
      _ = c * Real.exp (2 * α) := by rw [hN2]
  have hN_mul : ∀ c d : ℝ, c * Real.exp α * (d * Real.exp α) = c * d * Real.exp (2 * α) :=
    fun c d => by calc c * Real.exp α * (d * Real.exp α) = c * d * Real.exp α ^ 2 := by ring
      _ = c * d * Real.exp (2 * α) := by rw [hN2]
  funext q
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_1]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
    rw [hN_mul, hN_sq2]; ring
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_1]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
    rw [hN_mul, hN_sq2]; ring
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_1, fin4_cases_2]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_1, fin4_cases_3]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]

private lemma hd2g4_adm_sph_p2 (α β a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    let e2a := Real.exp (2 * α)
    let e2b := Real.exp (2 * β)
    let N := Real.exp α
    let Nt := a_t * N
    let Ntt := (att + a_t ^ 2) * N
    let Nx : Fin 3 → ℝ := ![ar * N, 0, 0]
    let Ntx : Fin 3 → ℝ := ![(atr + a_t * ar) * N, 0, 0]
    let Nxx : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(arr + ar ^ 2) * N, 0, 0]
    let dgam_t : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2 * bt * e2b, 0, 0]
    let dgam_tt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 * btt + 4 * bt ^ 2) * e2b, 0, 0]
    let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![2 * br * e2b, 2 * r, 2 * r * Real.sin θ ^ 2]
      | 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * Real.sin θ * Real.cos θ]
      | 2 => 0
    let dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![(2 * btr + 4 * bt * br) * e2b, 0, 0]
      | _ => 0
    let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q =>
      match p, q with
      | 0, 0 => Matrix.diagonal ![(2 * brr + 4 * br ^ 2) * e2b, 2, 2 * Real.sin θ ^ 2]
      | 0, 1 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 0 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
      | _, _ => 0
    d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx 2 =
      d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 2 := by
  intro e2a e2b N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx
  funext q
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_2]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_1, fin4_cases_2]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_2]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_2, fin4_cases_3]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]

private lemma hd2g4_adm_sph_p3 (α β a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    let e2a := Real.exp (2 * α)
    let e2b := Real.exp (2 * β)
    let N := Real.exp α
    let Nt := a_t * N
    let Ntt := (att + a_t ^ 2) * N
    let Nx : Fin 3 → ℝ := ![ar * N, 0, 0]
    let Ntx : Fin 3 → ℝ := ![(atr + a_t * ar) * N, 0, 0]
    let Nxx : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(arr + ar ^ 2) * N, 0, 0]
    let dgam_t : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2 * bt * e2b, 0, 0]
    let dgam_tt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 * btt + 4 * bt ^ 2) * e2b, 0, 0]
    let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![2 * br * e2b, 2 * r, 2 * r * Real.sin θ ^ 2]
      | 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * Real.sin θ * Real.cos θ]
      | 2 => 0
    let dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![(2 * btr + 4 * bt * br) * e2b, 0, 0]
      | _ => 0
    let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q =>
      match p, q with
      | 0, 0 => Matrix.diagonal ![(2 * brr + 4 * br ^ 2) * e2b, 2, 2 * Real.sin θ ^ 2]
      | 0, 1 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 0 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
      | _, _ => 0
    d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx 3 =
      d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 3 := by
  intro e2a e2b N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx
  funext q
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_3]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_1, fin4_cases_3]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_2, fin4_cases_3]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  · dsimp only [Nt, Ntt, Nx, Ntx, Nxx, dgam_tt, dgam_tx, dgam_xx, N, e2a]
    simp [d2gADM0, d2gSphTD4, fin4_cases_3]
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]

private lemma hd2g4_adm_sph_eq (α β a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (hN2 : Real.exp α ^ 2 = Real.exp (2 * α)) :
    let e2a := Real.exp (2 * α)
    let e2b := Real.exp (2 * β)
    let N := Real.exp α
    let Nt := a_t * N
    let Ntt := (att + a_t ^ 2) * N
    let Nx : Fin 3 → ℝ := ![ar * N, 0, 0]
    let Ntx : Fin 3 → ℝ := ![(atr + a_t * ar) * N, 0, 0]
    let Nxx : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(arr + ar ^ 2) * N, 0, 0]
    let dgam_t : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2 * bt * e2b, 0, 0]
    let dgam_tt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 * btt + 4 * bt ^ 2) * e2b, 0, 0]
    let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![2 * br * e2b, 2 * r, 2 * r * Real.sin θ ^ 2]
      | 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * Real.sin θ * Real.cos θ]
      | 2 => 0
    let dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![(2 * btr + 4 * bt * br) * e2b, 0, 0]
      | _ => 0
    let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q =>
      match p, q with
      | 0, 0 => Matrix.diagonal ![(2 * brr + 4 * br ^ 2) * e2b, 2, 2 * Real.sin θ ^ 2]
      | 0, 1 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 0 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
      | _, _ => 0
    d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx =
      d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ := by
  intro e2a e2b N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx
  funext p
  rcases fin4_cases p with rfl | rfl | rfl | rfl
  · exact hd2g4_adm_sph_p0 α β a_t ar bt br att atr arr btt btr brr r θ hN2
  · exact hd2g4_adm_sph_p1 α β a_t ar bt br att atr arr btt btr brr r θ hN2
  · exact hd2g4_adm_sph_p2 α β a_t ar bt br att atr arr btt btr brr r θ
  · exact hd2g4_adm_sph_p3 α β a_t ar bt br att atr arr btt btr brr r θ

private lemma adm_gSphTD4_instantiation
    (α β a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    let e2a := Real.exp (2 * α)
    let e2b := Real.exp (2 * β)
    let N := Real.exp α
    let Nx : Fin 3 → ℝ := ![ar * N, 0, 0]
    let gam3Inv := gamSph3Inv e2b r θ
    let dgam_t : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2 * bt * e2b, 0, 0]
    let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![2 * br * e2b, 2 * r, 2 * r * Real.sin θ ^ 2]
      | 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * Real.sin θ * Real.cos θ]
      | 2 => 0
    let dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![(2 * btr + 4 * bt * br) * e2b, 0, 0]
      | _ => 0
    let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q =>
      match p, q with
      | 0, 0 => Matrix.diagonal ![(2 * brr + 4 * br ^ 2) * e2b, 2, 2 * Real.sin θ ^ 2]
      | 0, 1 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 0 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
      | 1, 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
      | _, _ => 0
    let gamSph := gammaSphTD4 e2a e2b a_t ar bt br r θ
    let dgamSph := dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
    let gSph := gSphTD4 e2a e2b r θ
    let gSphInv := gSphTD4Inv e2a e2b r θ
    let G4 := einstein4 gSph gSphInv gamSph dgamSph
    let K := extrinsicK0 N dgam_t
    let dK_x := dExtrinsicK0_x N Nx dgam_t dgam_tx
    let dg3Inv := dgInv3OfDg gam3Inv dgam_x
    let gam3Chr := koszul3 gam3Inv dgam_x
    let dgam3Chr := dkoszul3 gam3Inv dgam_x dgam_xx
    let Rsc3 := ricciScalar3 gam3Inv (ricci3 gam3Chr dgam3Chr)
    let n := nUnitADM0 N
    2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
      Rsc3 + admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K ∧
    (∀ i : Fin 3, -∑ mu : Fin 4, n mu * G4 mu i.succ =
      admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i) := by
  intro e2a e2b N Nx gam3Inv dgam_t dgam_x dgam_tx dgam_xx
    gamSph dgamSph gSph gSphInv G4 K dK_x dg3Inv gam3Chr dgam3Chr Rsc3 n
  let Nt := a_t * N
  let Ntt := (att + a_t ^ 2) * N
  let Ntx : Fin 3 → ℝ := ![(atr + a_t * ar) * N, 0, 0]
  let Nxx : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(arr + ar ^ 2) * N, 0, 0]
  let gam3 := gamSph3 e2b r θ
  let dgam_tt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 * btt + 4 * bt ^ 2) * e2b, 0, 0]
  have hN : N ≠ 0 := Real.exp_ne_zero _
  have ha_ne : e2a ≠ 0 := Real.exp_ne_zero _
  have hb_ne : e2b ≠ 0 := Real.exp_ne_zero _
  have hN2 : N ^ 2 = e2a := by
    dsimp [N, e2a]
    rw [← Real.exp_nat_mul]
    norm_num
  have hinv3 : gam3 * gam3Inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gam3, gam3Inv, gamSph3, gamSph3Inv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      try field_simp [hb_ne, hr, hs]
  have hadm := adm_constraints_abstract N Nt Ntt Nx Ntx Nxx gam3 gam3Inv dgam_t dgam_tt
    dgam_x dgam_tx dgam_xx hN
    (fun i j => diagonal3_symm _ i j)
    (fun i j => diagonal3_symm _ i j)
    hinv3
    (fun i j => diagonal3_symm _ i j)
    (fun k i j => by fin_cases k <;> first | exact diagonal3_symm _ i j | rfl)
    (fun k i j => by fin_cases k <;> first | exact diagonal3_symm _ i j | rfl)
  have hg4_eq : gADM0 N gam3 = gSph := by
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [gADM0, gam3, gamSph3, gSph, gSphTD4, fin4_cases_1, fin4_cases_2, fin4_cases_3, hN2]
  have hg4Inv_eq : gADM0Inv N gam3Inv = gSphInv := by
    ext mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [gADM0Inv, gam3Inv, gamSph3Inv, gSphInv, gSphTD4Inv,
        fin4_cases_1, fin4_cases_2, fin4_cases_3, hN2]
  have hN_mul : ∀ c d : ℝ, c * Real.exp α * (d * Real.exp α) = c * d * Real.exp (2 * α) :=
    fun c d => by calc c * Real.exp α * (d * Real.exp α) = c * d * Real.exp α ^ 2 := by ring
      _ = c * d * Real.exp (2 * α) := by rw [hN2]
  have hdg4_eq : dgADM0 N Nt Nx dgam_t dgam_x = dgSphTD4 e2a e2b a_t ar bt br r θ := by
    funext p
    rcases fin4_cases p with rfl | rfl | rfl | rfl
    · dsimp only [Nt, Nx, dgam_t, dgam_x, N, e2a]
      simp [dgADM0, dgSphTD4]
      ext mu nu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
        simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
      rw [hN_mul]
    · dsimp only [Nt, Nx, dgam_t, dgam_x, N, e2a]
      simp [dgADM0, dgSphTD4, fin4_cases_1]
      ext mu nu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
        simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
      rw [hN_mul]
    · dsimp only [Nt, Nx, dgam_t, dgam_x, N, e2a]
      simp [dgADM0, dgSphTD4, fin4_cases_2]
      ext mu nu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
        simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
    · dsimp only [Nt, Nx, dgam_t, dgam_x, N, e2a]
      simp [dgADM0, dgSphTD4, fin4_cases_3]
      ext mu nu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
        simp [fin4_cases_1, fin4_cases_2, fin4_cases_3]
  have hd2g4_eq : d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx =
      d2gSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ :=
    hd2g4_adm_sph_eq α β a_t ar bt br att atr arr btt btr brr r θ hN2
  have hgam_eq : koszul4 (gADM0Inv N gam3Inv) (dgADM0 N Nt Nx dgam_t dgam_x) = gamSph := by
    rw [hg4Inv_eq, hdg4_eq]
    exact koszul4_gSphTD4_eq e2a e2b a_t ar bt br r θ ha_ne hb_ne hr hs
  have hdgam_eq : dkoszul4 (gADM0Inv N gam3Inv) (dgADM0 N Nt Nx dgam_t dgam_x)
      (d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx) = dgamSph := by
    rw [hg4Inv_eq, hdg4_eq, hd2g4_eq]
    exact dkoszul4_gSphTD4_eq e2a e2b a_t ar bt br att atr arr btt btr brr r θ ha_ne hb_ne hr hs
  have hG_eq : einstein4 (gADM0 N gam3) (gADM0Inv N gam3Inv)
      (koszul4 (gADM0Inv N gam3Inv) (dgADM0 N Nt Nx dgam_t dgam_x))
      (dkoszul4 (gADM0Inv N gam3Inv) (dgADM0 N Nt Nx dgam_t dgam_x)
        (d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx)) = G4 := by
    rw [hgam_eq, hdgam_eq, hg4_eq, hg4Inv_eq]
  dsimp only at hadm
  rw [hG_eq] at hadm
  exact ⟨hadm.2.1, hadm.2.2⟩

set_option maxHeartbeats 800000 in
private lemma adm_gPG4_nonzero_shift {G M : ℝ} {x : Fin 4 → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hx1 : 0 < x 1) (hs : Real.sin (x 2) ≠ 0) :
    let R := x 1
    let θ := x 2
    let gam3Inv := gamSph3Inv 1 R θ
    let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![0, 2 * R, 2 * R * Real.sin θ ^ 2]
      | 1 => Matrix.diagonal ![0, 0, 2 * R ^ 2 * Real.sin θ * Real.cos θ]
      | 2 => 0
    let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q =>
      match p, q with
      | 0, 0 => Matrix.diagonal ![0, 2, 2 * Real.sin θ ^ 2]
      | 0, 1 => Matrix.diagonal ![0, 0, 4 * R * Real.sin θ * Real.cos θ]
      | 1, 0 => Matrix.diagonal ![0, 0, 4 * R * Real.sin θ * Real.cos θ]
      | 1, 1 => Matrix.diagonal ![0, 0, 2 * R ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
      | _, _ => 0
    let K := admPG_K G M R θ
    let dK_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k =>
      match k with
      | 0 => Matrix.diagonal ![vppPG G M R, vPG G M R + R * vpPG G M R,
          (vPG G M R + R * vpPG G M R) * Real.sin θ ^ 2]
      | 1 => Matrix.diagonal ![0, 0, 2 * R * vPG G M R * Real.sin θ * Real.cos θ]
      | 2 => 0
    let dg3Inv := dgInv3OfDg gam3Inv dgam_x
    let gam3Chr := koszul3 gam3Inv dgam_x
    let dgam3Chr := dkoszul3 gam3Inv dgam_x dgam_xx
    let Rsc3 := ricciScalar3 gam3Inv (ricci3 gam3Chr dgam3Chr)
    let n := admPG_nUnit G M R
    let G4 := einstein4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x)
    (∑ mu : Fin 4, ∑ nu : Fin 4, gPG4 G M x mu nu * n mu * n nu = -1) ∧
    (Rsc3 = 0) ∧
    (2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
      Rsc3 + admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K) ∧
    (∀ i : Fin 3, -∑ mu : Fin 4, n mu * G4 mu i.succ =
      admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i) := by
  intro R θ gam3Inv dgam_x dgam_xx K dK_x dg3Inv gam3Chr dgam3Chr Rsc3 n G4
  have hR : R ≠ 0 := hx1.ne'
  have hsin : Real.sin θ ≠ 0 := hs
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  have hnorm : (∑ mu : Fin 4, ∑ nu : Fin 4, gPG4 G M x mu nu * n mu * n nu) = -1 := by
    simp [Fin.sum_univ_four, gPG4, n, admPG_nUnit]
    ring
  have hG0 : ∀ mu nu : Fin 4, G4 mu nu = 0 := einstein4_gPG4_zero hG hM hx1 hs
  have hR3_0 : Rsc3 = 0 := by
    have hR3_ij : ∀ i j : Fin 3, ricci3 gam3Chr dgam3Chr i j = 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [ricci3, dgam3Chr, dkoszul3, dgInv3OfDg, gam3Chr, koszul3, Fin.sum_univ_three,
          gam3Inv, gamSph3Inv, dgam_x, dgam_xx] <;>
        (try field_simp [hR, hsin]) <;>
        (try rw [hcos]) <;>
        (try ring)
    unfold Rsc3 ricciScalar3
    simp [hR3_ij]
  have hHam_pg : admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K = 0 := by
    have hKtr : admKTrace gam3Inv K = vpPG G M R + 2 * vPG G M R / R := by
      dsimp only [gam3Inv, K]
      unfold gamSph3Inv admPG_K
      rw [admKTrace_diagonal, Fin.sum_univ_three]
      dsimp
      field_simp [hR, hsin]
      ring
    have hKsq : admKSq gam3Inv K = vpPG G M R ^ 2 + 2 * vPG G M R ^ 2 / R ^ 2 := by
      dsimp only [gam3Inv, K]
      unfold gamSph3Inv admPG_K
      rw [admKSq_diagonal, Fin.sum_univ_three]
      dsimp
      field_simp [hR, hsin]
      ring
    rw [hKtr, hKsq]
    have hvp : vpPG G M R = -(vPG G M R) / (2 * R) := rfl
    rw [hvp]
    field_simp [hR]; ring
  have hMom_pg : ∀ i : Fin 3, admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i = 0 := by
    intro i
    have hvp : vpPG G M R = -(vPG G M R) / (2 * R) := rfl
    have hvpp : vppPG G M R = 3 * vPG G M R / (4 * R ^ 2) := rfl
    have hdg3_eq : dg3Inv = fun p => match p with
        | 0 => Matrix.diagonal ![0, -(2 / R ^ 3), -(2 / (R ^ 3 * Real.sin θ ^ 2))]
        | 1 => Matrix.diagonal ![0, 0, -(2 * Real.cos θ / (R ^ 2 * Real.sin θ ^ 3))]
        | 2 => 0 := by
      ext p a b
      rcases fin3_cases p with rfl | rfl | rfl
      · rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
          simp [dg3Inv, dgInv3OfDg, gam3Inv, gamSph3Inv, dgam_x] <;>
          (try field_simp [hR, hsin])
      · rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
          simp [dg3Inv, dgInv3OfDg, gam3Inv, gamSph3Inv, dgam_x];
          field_simp [hR, hsin]
      · rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
          simp [dg3Inv, dgInv3OfDg, gam3Inv, gamSph3Inv, dgam_x]
    have hgam3_0 : gam3Chr 0 = Matrix.diagonal ![0, -R, -(R * Real.sin θ ^ 2)] := by
      ext a b
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        simp [gam3Chr, koszul3, Fin.sum_univ_three, gam3Inv, gamSph3Inv, dgam_x]; ring
    have hgam3_1 : gam3Chr 1 = !![0, R⁻¹, 0; R⁻¹, 0, 0; 0, 0, -(Real.sin θ * Real.cos θ)] := by
      ext a b
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        simp [gam3Chr, koszul3, Fin.sum_univ_three, gam3Inv, gamSph3Inv, dgam_x] <;>
        (try field_simp [hR, hsin])
    have hgam3_2 : gam3Chr 2 = !![0, 0, R⁻¹; 0, 0, Real.cos θ / Real.sin θ; R⁻¹, Real.cos θ / Real.sin θ, 0] := by
      ext a b
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
        simp [gam3Chr, koszul3, Fin.sum_univ_three, gam3Inv, gamSph3Inv, dgam_x] <;>
        (try field_simp [hR, hsin])
    have hgam3_eq : ∀ s a b : Fin 3, gam3Chr s a b =
        (match s with
         | 0 => Matrix.diagonal ![0, -R, -(R * Real.sin θ ^ 2)]
         | 1 => !![0, R⁻¹, 0; R⁻¹, 0, 0; 0, 0, -(Real.sin θ * Real.cos θ)]
         | 2 => !![0, 0, R⁻¹; 0, 0, Real.cos θ / Real.sin θ; R⁻¹, Real.cos θ / Real.sin θ, 0]) a b := by
      intro s a b; rcases fin3_cases s with rfl | rfl | rfl <;> simp [hgam3_0, hgam3_1, hgam3_2]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [admMomDiv, Fin.sum_univ_three, hdg3_eq, hgam3_eq, gam3Inv, gamSph3Inv,
        K, admPG_K, dK_x, hvp, hvpp] <;>
      (try field_simp [hR, hsin]) <;> (try ring)
  refine ⟨hnorm, hR3_0, ?_, ?_⟩
  · simp [hG0, hR3_0, hHam_pg]
  · intro i; simp [hG0, hMom_pg i]

/-! ## §5. Exact Nonlinear Dynamical `4D` Solutions: Kasner, Vaidya, `pp`-Wave, & Oppenheimer-Snyder (`CRY-143`) -/

/-! ### §5.1 `4D` Anisotropic Kasner Vacuum (`ds^2 = -dt^2 + sum_i t^{2 p_i} dx_i^2`) -/

/-- `4D` anisotropic Kasner metric `diag(-1, t^{2 p_0}, t^{2 p_1}, t^{2 p_2})` (`t = x 0 > 0`). -/
noncomputable def gKasner4 (p : Fin 3 → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, x 0 ^ (2 * p 0), x 0 ^ (2 * p 1), x 0 ^ (2 * p 2)]

/-- Exact inverse of `gKasner4 p x` for `x 0 > 0`. -/
noncomputable def gKasner4Inv (p : Fin 3 → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, (x 0 ^ (2 * p 0))⁻¹, (x 0 ^ (2 * p 1))⁻¹, (x 0 ^ (2 * p 2))⁻¹]

/-- Coordinate partial derivatives `d_mu (gKasner4 p)_{alpha beta}`. -/
noncomputable def dgKasner4 (p : Fin 3 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.diagonal
      ![0, (2 * p 0 / x 0) * x 0 ^ (2 * p 0),
        (2 * p 1 / x 0) * x 0 ^ (2 * p 1), (2 * p 2 / x 0) * x 0 ^ (2 * p 2)]
  | _ => 0

/-- Closed-form Christoffel symbols `gammaKasner4` of the `4D` Kasner metric. -/
noncomputable def gammaKasner4 (p : Fin 3 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.diagonal
      ![0, (p 0 / x 0) * x 0 ^ (2 * p 0),
        (p 1 / x 0) * x 0 ^ (2 * p 1), (p 2 / x 0) * x 0 ^ (2 * p 2)]
  | 1 => !![0, p 0 / x 0, 0, 0; p 0 / x 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 2 => !![0, 0, p 1 / x 0, 0; 0, 0, 0, 0; p 1 / x 0, 0, 0, 0; 0, 0, 0, 0]
  | 3 => !![0, 0, 0, p 2 / x 0; 0, 0, 0, 0; 0, 0, 0, 0; p 2 / x 0, 0, 0, 0]

/-- Coordinate partial derivatives `d_alpha (gammaKasner4 p)^lam_{mu nu}`. -/
noncomputable def dgammaKasner4 (p : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => Matrix.diagonal
      ![0, (p 0 * (2 * p 0 - 1) / x 0 ^ 2) * x 0 ^ (2 * p 0),
        (p 1 * (2 * p 1 - 1) / x 0 ^ 2) * x 0 ^ (2 * p 1),
        (p 2 * (2 * p 2 - 1) / x 0 ^ 2) * x 0 ^ (2 * p 2)]
  | 0, 1 => !![0, -(p 0 / x 0 ^ 2), 0, 0; -(p 0 / x 0 ^ 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 0, 2 => !![0, 0, -(p 1 / x 0 ^ 2), 0; 0, 0, 0, 0; -(p 1 / x 0 ^ 2), 0, 0, 0; 0, 0, 0, 0]
  | 0, 3 => !![0, 0, 0, -(p 2 / x 0 ^ 2); 0, 0, 0, 0; 0, 0, 0, 0; -(p 2 / x 0 ^ 2), 0, 0, 0]
  | _, _ => 0

private lemma rpow_2p_hasDerivAt {t : ℝ} (ht : 0 < t) (q : ℝ) :
    HasDerivAt (fun s => s ^ (2 * q)) ((2 * q / t) * t ^ (2 * q)) t := by
  have hd := Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl ht.ne')
  refine hd.congr_deriv ?_
  have hsub : t ^ (2 * q - 1) = t ^ (2 * q) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  rw [hsub]
  ring

private lemma rpow_2p_div_hasDerivAt {t : ℝ} (ht : 0 < t) (q : ℝ) :
    HasDerivAt (fun s => (q / s) * s ^ (2 * q))
      ((q * (2 * q - 1) / t ^ 2) * t ^ (2 * q)) t := by
  have h1 : HasDerivAt (fun s => q / s) (-(q / t ^ 2)) t := by
    have hd := (hasDerivAt_const t q).fun_div (hasDerivAt_id' t) ht.ne'
    refine hd.congr_deriv ?_
    ring
  have h2 := rpow_2p_hasDerivAt ht q
  refine (h1.mul h2).congr_deriv ?_
  first | (field_simp [ht.ne']; done) | (field_simp [ht.ne']; ring)

private lemma gKasner4_mul_inv {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0) :
    gKasner4 p x * gKasner4Inv p x = 1 := by
  have h0 : x 0 ^ (2 * p 0) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h1 : x 0 ^ (2 * p 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h2 : x 0 ^ (2 * p 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gKasner4, gKasner4Inv, Matrix.mul_apply, Fin.sum_univ_four, h0, h1, h2]

private lemma koszul4_gKasner4_eq {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (lam mu nu : Fin 4) :
    koszul4 (gKasner4Inv p x) (dgKasner4 p x) lam mu nu = gammaKasner4 p x lam mu nu := by
  have h0 : x 0 ^ (2 * p 0) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h1 : x 0 ^ (2 * p 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h2 : x 0 ^ (2 * p 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [koszul4, Fin.sum_univ_four, gKasner4Inv, dgKasner4, gammaKasner4] <;>
    field_simp [h0, h1, h2]

private lemma dgKasner4_hasDerivAt {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (mu a b : Fin 4) :
    HasDerivAt (fun s => gKasner4 p (update4 x mu s) a b) (dgKasner4 p x mu a b) (x mu) := by
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    fin_cases a <;> fin_cases b <;>
    simp [gKasner4, dgKasner4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | exact rpow_2p_hasDerivAt hx0 (p 0)
      | exact rpow_2p_hasDerivAt hx0 (p 1)
      | exact rpow_2p_hasDerivAt hx0 (p 2)

private lemma dgammaKasner4_hasDerivAt {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (q lam a b : Fin 4) :
    HasDerivAt (fun s => gammaKasner4 p (update4 x q s) lam a b)
      (dgammaKasner4 p x q lam a b) (x q) := by
  have hinv_r : ∀ c : ℝ, HasDerivAt (fun s => c / s) (-(c / x 0 ^ 2)) (x 0) := fun c => by
    have hd := (hasDerivAt_const (x 0) c).fun_div (hasDerivAt_id' (x 0)) hx0.ne'
    refine hd.congr_deriv ?_; ring
  rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    fin_cases lam <;> fin_cases a <;> fin_cases b <;>
    simp [gammaKasner4, dgammaKasner4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | exact rpow_2p_div_hasDerivAt hx0 (p 0)
      | exact rpow_2p_div_hasDerivAt hx0 (p 1)
      | exact rpow_2p_div_hasDerivAt hx0 (p 2)
      | exact hinv_r (p 0)
      | exact hinv_r (p 1)
      | exact hinv_r (p 2)

set_option maxHeartbeats 400000 in
private lemma gKasner4_kret_a0 {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (hid_0 : p 0 ^ 2 * (p 0 - 1) ^ 2 + p 1 ^ 2 * (p 1 - 1) ^ 2 + p 2 ^ 2 * (p 2 - 1) ^ 2 =
      -(2 * p 0 * p 1 * p 2)) :
    (∑ b : Fin 4,
      (riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 0 1 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 0 1 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 0 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 0 2 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 0 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 0 3 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 1 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 1 2 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 1 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 1 3 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 2 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 b 2 3)) =
      -(2 * p 0 * p 1 * p 2 / x 0 ^ 4) := by
  have h0 : x 0 ^ (2 * p 0) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h1 : x 0 ^ (2 * p 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h2 : x 0 ^ (2 * p 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have ht01 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 1 0 1 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 1 0 1 =
      p 0 ^ 2 * (p 0 - 1) ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    first | (field_simp [hx0.ne', h0]; done) | (field_simp [hx0.ne', h0]; ring)
  have ht02 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 2 0 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 2 0 2 =
      p 1 ^ 2 * (p 1 - 1) ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    first | (field_simp [hx0.ne', h1]; done) | (field_simp [hx0.ne', h1]; ring)
  have ht03 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 3 0 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 3 0 3 =
      p 2 ^ 2 * (p 2 - 1) ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    first | (field_simp [hx0.ne', h2]; done) | (field_simp [hx0.ne', h2]; ring)
  simp only [Fin.sum_univ_four, ht01, ht02, ht03]
  simp [Fin.sum_univ_four, riemannDown4, riemann4, gKasner4, gammaKasner4, dgammaKasner4]
  field_simp [hx0.ne']
  linear_combination hid_0

set_option maxHeartbeats 400000 in
private lemma gKasner4_kret_a1 {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (hS2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1)
    (hp0_cube : p 0 ^ 2 * (1 - p 0) = -(p 0 * p 1 * p 2)) :
    (∑ b : Fin 4,
      (riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 0 1 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 0 1 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 0 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 0 2 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 0 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 0 3 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 1 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 1 2 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 1 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 1 3 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 2 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 b 2 3)) =
      -(2 * p 0 * p 1 * p 2 / x 0 ^ 4) := by
  have h0 : x 0 ^ (2 * p 0) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h1 : x 0 ^ (2 * p 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h2 : x 0 ^ (2 * p 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have ht10 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 0 0 1 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 0 0 1 =
      p 0 ^ 2 * (p 0 - 1) ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    first | (field_simp [hx0.ne', h0]; done) | (field_simp [hx0.ne', h0]; ring)
  have ht12 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 2 1 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 2 1 2 =
      p 0 ^ 2 * p 1 ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    field_simp [hx0.ne', h0, h1]
  have ht13 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 3 1 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 1 3 1 3 =
      p 0 ^ 2 * p 2 ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    field_simp [hx0.ne', h0, h2]
  simp only [Fin.sum_univ_four, ht10, ht12, ht13]
  simp [Fin.sum_univ_four, riemannDown4, riemann4, gKasner4, gammaKasner4, dgammaKasner4]
  field_simp [hx0.ne']
  linear_combination p 0 ^ 2 * hS2 + 2 * hp0_cube

set_option maxHeartbeats 400000 in
private lemma gKasner4_kret_a2 {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (hS2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1)
    (hp1_cube : p 1 ^ 2 * (1 - p 1) = -(p 0 * p 1 * p 2)) :
    (∑ b : Fin 4,
      (riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 0 1 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 0 1 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 0 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 0 2 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 0 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 0 3 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 1 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 1 2 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 1 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 1 3 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 2 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 b 2 3)) =
      -(2 * p 0 * p 1 * p 2 / x 0 ^ 4) := by
  have h0 : x 0 ^ (2 * p 0) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h1 : x 0 ^ (2 * p 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h2 : x 0 ^ (2 * p 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have ht20 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 0 0 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 0 0 2 =
      p 1 ^ 2 * (p 1 - 1) ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    first | (field_simp [hx0.ne', h1]; done) | (field_simp [hx0.ne', h1]; ring)
  have ht21 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 1 1 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 1 1 2 =
      p 0 ^ 2 * p 1 ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    field_simp [hx0.ne', h0, h1]
  have ht23 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 3 2 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 2 3 2 3 =
      p 1 ^ 2 * p 2 ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    field_simp [hx0.ne', h1, h2]
  simp only [Fin.sum_univ_four, ht20, ht21, ht23]
  simp [Fin.sum_univ_four, riemannDown4, riemann4, gKasner4, gammaKasner4, dgammaKasner4]
  field_simp [hx0.ne']
  linear_combination p 1 ^ 2 * hS2 + 2 * hp1_cube

set_option maxHeartbeats 400000 in
private lemma gKasner4_kret_a3 {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (hS2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1)
    (hp2_cube : p 2 ^ 2 * (1 - p 2) = -(p 0 * p 1 * p 2)) :
    (∑ b : Fin 4,
      (riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 0 1 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 0 1 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 0 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 0 2 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 0 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 0 3 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 1 2 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 1 2 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 1 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 1 3 +
       riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 2 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 b 2 3)) =
      -(2 * p 0 * p 1 * p 2 / x 0 ^ 4) := by
  have h0 : x 0 ^ (2 * p 0) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h1 : x 0 ^ (2 * p 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h2 : x 0 ^ (2 * p 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have ht30 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 0 0 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 0 0 3 =
      p 2 ^ 2 * (p 2 - 1) ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    first | (field_simp [hx0.ne', h2]; done) | (field_simp [hx0.ne', h2]; ring)
  have ht31 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 1 1 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 1 1 3 =
      p 0 ^ 2 * p 2 ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    field_simp [hx0.ne', h0, h2]
  have ht32 : riemannDown4 (gKasner4 p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 2 2 3 *
        riemannUp4 (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 3 2 2 3 =
      p 1 ^ 2 * p 2 ^ 2 / x 0 ^ 4 := by
    simp [riemannDown4, riemannUp4, riemann4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4]
    field_simp [hx0.ne', h1, h2]
  simp only [Fin.sum_univ_four, ht30, ht31, ht32]
  simp [Fin.sum_univ_four, riemannDown4, riemann4, gKasner4, gammaKasner4, dgammaKasner4]
  field_simp [hx0.ne']
  linear_combination p 2 ^ 2 * hS2 + 2 * hp2_cube

private lemma kretschmann4_gKasner4_eq {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (hS1 : p 0 + p 1 + p 2 = 1) (hS2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    kretschmann4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) =
      -(16 * p 0 * p 1 * p 2 / x 0 ^ 4) := by
  have hgInv_sym : ∀ i j : Fin 4, gKasner4Inv p x i j = gKasner4Inv p x j i :=
    fun i j => by simp only [gKasner4Inv]; exact diagonal_symm _ i j
  rw [kretschmann4_eq_upper_tri _ _ _ _ hgInv_sym, Fin.sum_univ_four]
  have hp_prod : p 0 * p 1 + p 0 * p 2 + p 1 * p 2 = 0 := by
    have h : 2 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) =
        (p 0 + p 1 + p 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by ring
    rw [hS1, hS2] at h; linarith
  have hid_0 : p 0 ^ 2 * (p 0 - 1) ^ 2 + p 1 ^ 2 * (p 1 - 1) ^ 2 + p 2 ^ 2 * (p 2 - 1) ^ 2 =
      -(2 * p 0 * p 1 * p 2) := by
    have hp0 : p 0 ^ 2 * (p 0 - 1) = p 0 * p 1 * p 2 := by
      calc p 0 ^ 2 * (p 0 - 1) = p 0 ^ 2 * (p 0 - (p 0 + p 1 + p 2)) := by rw [hS1]
        _ = -p 0 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) + p 0 * p 1 * p 2 := by ring
        _ = p 0 * p 1 * p 2 := by rw [hp_prod]; ring
    have hp1 : p 1 ^ 2 * (p 1 - 1) = p 0 * p 1 * p 2 := by
      calc p 1 ^ 2 * (p 1 - 1) = p 1 ^ 2 * (p 1 - (p 0 + p 1 + p 2)) := by rw [hS1]
        _ = -p 1 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) + p 0 * p 1 * p 2 := by ring
        _ = p 0 * p 1 * p 2 := by rw [hp_prod]; ring
    have hp2 : p 2 ^ 2 * (p 2 - 1) = p 0 * p 1 * p 2 := by
      calc p 2 ^ 2 * (p 2 - 1) = p 2 ^ 2 * (p 2 - (p 0 + p 1 + p 2)) := by rw [hS1]
        _ = -p 2 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) + p 0 * p 1 * p 2 := by ring
        _ = p 0 * p 1 * p 2 := by rw [hp_prod]; ring
    calc p 0 ^ 2 * (p 0 - 1) ^ 2 + p 1 ^ 2 * (p 1 - 1) ^ 2 + p 2 ^ 2 * (p 2 - 1) ^ 2
        = (p 0 ^ 2 * (p 0 - 1)) * (p 0 - 1) + (p 1 ^ 2 * (p 1 - 1)) * (p 1 - 1) +
            (p 2 ^ 2 * (p 2 - 1)) * (p 2 - 1) := by ring
      _ = (p 0 * p 1 * p 2) * (p 0 + p 1 + p 2 - 3) := by rw [hp0, hp1, hp2]; ring
      _ = -(2 * p 0 * p 1 * p 2) := by rw [hS1]; ring
  have hp0_cube : p 0 ^ 2 * (1 - p 0) = -(p 0 * p 1 * p 2) := by
    calc p 0 ^ 2 * (1 - p 0) = p 0 ^ 2 * (p 1 + p 2) := by rw [← hS1]; ring
      _ = p 0 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) - p 0 * p 1 * p 2 := by ring
      _ = -(p 0 * p 1 * p 2) := by rw [hp_prod]; ring
  have hp1_cube : p 1 ^ 2 * (1 - p 1) = -(p 0 * p 1 * p 2) := by
    calc p 1 ^ 2 * (1 - p 1) = p 1 ^ 2 * (p 0 + p 2) := by rw [← hS1]; ring
      _ = p 1 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) - p 0 * p 1 * p 2 := by ring
      _ = -(p 0 * p 1 * p 2) := by rw [hp_prod]; ring
  have hp2_cube : p 2 ^ 2 * (1 - p 2) = -(p 0 * p 1 * p 2) := by
    calc p 2 ^ 2 * (1 - p 2) = p 2 ^ 2 * (p 0 + p 1) := by rw [← hS1]; ring
      _ = p 2 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) - p 0 * p 1 * p 2 := by ring
      _ = -(p 0 * p 1 * p 2) := by rw [hp_prod]; ring
  rw [gKasner4_kret_a0 hx0 hid_0, gKasner4_kret_a1 hx0 hS2 hp0_cube,
    gKasner4_kret_a2 hx0 hS2 hp1_cube, gKasner4_kret_a3 hx0 hS2 hp2_cube]
  ring

set_option maxHeartbeats 400000 in
private lemma einstein4_gKasner4_laws {p : Fin 3 → ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0) :
    (einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 0 =
      ((p 0 + p 1 + p 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) / (2 * x 0 ^ 2)) ∧
    ((p 0 + p 1 + p 2 = 1 → p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 →
      (∀ mu nu : Fin 4,
        einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) mu nu = 0) ∧
      ricciScalar4 (gKasner4Inv p x) (ricci4 (gammaKasner4 p x) (dgammaKasner4 p x)) = 0 ∧
      (∀ nu : Fin 4,
        divCov2Down4 (gKasner4Inv p x) (gammaKasner4 p x)
          (einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x))
          (fun _ _ _ => 0) nu = 0) ∧
      kretschmann4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) =
        -(16 * p 0 * p 1 * p 2 / x 0 ^ 4))) := by
  have h0 : x 0 ^ (2 * p 0) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h1 : x 0 ^ (2 * p 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h2 : x 0 ^ (2 * p 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have hg00 : einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 0 =
      ((p 0 + p 1 + p 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) / (2 * x 0 ^ 2) := by
    simp only [einstein4, ricciScalar4, ricci4, Fin.sum_univ_four,
      gKasner4, gKasner4Inv, gammaKasner4, dgammaKasner4, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply]
    simp
    field_simp [hx0.ne', h0, h1, h2]
    ring
  refine ⟨hg00, fun hS1 hS2 => ?_⟩
  have hRic_zero : ∀ mu nu : Fin 4,
      ricci4 (gammaKasner4 p x) (dgammaKasner4 p x) mu nu = 0 := by
    have h11 : ricci4 (gammaKasner4 p x) (dgammaKasner4 p x) 1 1 = 0 := by
      have hid : ricci4 (gammaKasner4 p x) (dgammaKasner4 p x) 1 1 =
          p 0 * (p 0 + p 1 + p 2 - 1) * x 0 ^ (2 * p 0) / x 0 ^ 2 := by
        simp only [ricci4, Fin.sum_univ_four, gammaKasner4, dgammaKasner4, Matrix.diagonal_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply]
        simp
        first | (field_simp [hx0.ne']; done) | (field_simp [hx0.ne']; ring)
      rw [hid, hS1]; ring
    have h22 : ricci4 (gammaKasner4 p x) (dgammaKasner4 p x) 2 2 = 0 := by
      have hid : ricci4 (gammaKasner4 p x) (dgammaKasner4 p x) 2 2 =
          p 1 * (p 0 + p 1 + p 2 - 1) * x 0 ^ (2 * p 1) / x 0 ^ 2 := by
        simp only [ricci4, Fin.sum_univ_four, gammaKasner4, dgammaKasner4, Matrix.diagonal_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply]
        simp
        first | (field_simp [hx0.ne']; done) | (field_simp [hx0.ne']; ring)
      rw [hid, hS1]; ring
    have h33 : ricci4 (gammaKasner4 p x) (dgammaKasner4 p x) 3 3 = 0 := by
      have hid : ricci4 (gammaKasner4 p x) (dgammaKasner4 p x) 3 3 =
          p 2 * (p 0 + p 1 + p 2 - 1) * x 0 ^ (2 * p 2) / x 0 ^ 2 := by
        simp only [ricci4, Fin.sum_univ_four, gammaKasner4, dgammaKasner4, Matrix.diagonal_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply]
        simp
        first | (field_simp [hx0.ne']; done) | (field_simp [hx0.ne']; ring)
      rw [hid, hS1]; ring
    intro mu nu
    fin_cases mu <;> fin_cases nu
    · simp only [ricci4, Fin.sum_univ_four, gammaKasner4, dgammaKasner4, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply]
      simp
      field_simp [hx0.ne']
      linarith [hS1, hS2]
    all_goals
      first
        | exact h11
        | exact h22
        | exact h33
        | (simp only [ricci4, Fin.sum_univ_four, gammaKasner4, dgammaKasner4, Matrix.diagonal_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply]; simp)
  have hRsc : ricciScalar4 (gKasner4Inv p x) (ricci4 (gammaKasner4 p x) (dgammaKasner4 p x)) = 0 := by
    simp [ricciScalar4, hRic_zero]
  have hEin : ∀ mu nu : Fin 4,
      einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) mu nu = 0 := by
    intro mu nu; simp [einstein4, hRic_zero, hRsc]
  have hBianchi : ∀ nu : Fin 4,
      divCov2Down4 (gKasner4Inv p x) (gammaKasner4 p x)
        (einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x))
        (fun _ _ _ => 0) nu = 0 := by
    intro nu; simp [divCov2Down4, covDeriv2Down4, hEin]
  exact ⟨hEin, hRsc, hBianchi, kretschmann4_gKasner4_eq hx0 hS1 hS2⟩

/-! ### §5.2 `4D` Vaidya Radiating Null-Dust Metric (`ds^2 = -(1 - 2 G M(v)/r) dv^2 + 2 dv dr + r^2 dOmega^2`) -/

/-- Vaidya metric function `f(v, r) = 1 - 2 G M(v) / r`. -/
noncomputable def fVaidya (G M_val r : ℝ) : ℝ := 1 - 2 * G * M_val / r

/-- `4D` dynamical Vaidya metric in Eddington-Finkelstein coordinates `(v, r, theta, phi)`. -/
noncomputable def gVaidya4 (G : ℝ) (M : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(fVaidya G (M (x 0)) (x 1)), 1, 0, 0;
     1, 0, 0, 0;
     0, 0, x 1 ^ 2, 0;
     0, 0, 0, x 1 ^ 2 * Real.sin (x 2) ^ 2]

/-- Exact inverse of `gVaidya4 G M x` for `x 1 != 0`, `sin (x 2) != 0`. -/
noncomputable def gVaidya4Inv (G : ℝ) (M : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, fVaidya G (M (x 0)) (x 1), 0, 0;
     0, 0, (x 1 ^ 2)⁻¹, 0;
     0, 0, 0, (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹]

/-- Coordinate partial derivatives `d_mu (gVaidya4 G M)_{alpha beta}`. -/
noncomputable def dgVaidya4 (G : ℝ) (M Mp : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![2 * G * Mp (x 0) / x 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1 => Matrix.diagonal
      ![-(2 * G * M (x 0) / x 1 ^ 2), 0, 2 * x 1, 2 * x 1 * Real.sin (x 2) ^ 2]
  | 2 => Matrix.diagonal ![0, 0, 0, 2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2)]
  | 3 => 0

/-- Closed-form Christoffel symbols `gammaVaidya4` of the `4D` dynamical Vaidya metric. -/
noncomputable def gammaVaidya4 (G : ℝ) (M Mp : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![G * M (x 0) / x 1 ^ 2, 0, 0, 0;
            0, 0, 0, 0;
            0, 0, -(x 1), 0;
            0, 0, 0, -(x 1 * Real.sin (x 2) ^ 2)]
  | 1 => !![G * Mp (x 0) / x 1 + fVaidya G (M (x 0)) (x 1) * G * M (x 0) / x 1 ^ 2,
              -(G * M (x 0) / x 1 ^ 2), 0, 0;
            -(G * M (x 0) / x 1 ^ 2), 0, 0, 0;
            0, 0, -(x 1 * fVaidya G (M (x 0)) (x 1)), 0;
            0, 0, 0, -(x 1 * fVaidya G (M (x 0)) (x 1) * Real.sin (x 2) ^ 2)]
  | 2 => !![0, 0, 0, 0;
            0, 0, 1 / x 1, 0;
            0, 1 / x 1, 0, 0;
            0, 0, 0, -(Real.sin (x 2) * Real.cos (x 2))]
  | 3 => !![0, 0, 0, 0;
            0, 0, 0, 1 / x 1;
            0, 0, 0, Real.cos (x 2) / Real.sin (x 2);
            0, 1 / x 1, Real.cos (x 2) / Real.sin (x 2), 0]

/-- Coordinate partial derivatives `d_alpha (gammaVaidya4 G M Mp)^lam_{mu nu}`. -/
noncomputable def dgammaVaidya4 (G : ℝ) (M Mp Mpp : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => !![G * Mp (x 0) / x 1 ^ 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 0, 1 => !![G * Mpp (x 0) / x 1 + fVaidya G (M (x 0)) (x 1) * G * Mp (x 0) / x 1 ^ 2 -
                2 * G ^ 2 * M (x 0) * Mp (x 0) / x 1 ^ 3,
                -(G * Mp (x 0) / x 1 ^ 2), 0, 0;
              -(G * Mp (x 0) / x 1 ^ 2), 0, 0, 0;
              0, 0, 2 * G * Mp (x 0), 0;
              0, 0, 0, 2 * G * Mp (x 0) * Real.sin (x 2) ^ 2]
  | 1, 0 => !![-(2 * G * M (x 0) / x 1 ^ 3), 0, 0, 0;
              0, 0, 0, 0;
              0, 0, -1, 0;
              0, 0, 0, -(Real.sin (x 2) ^ 2)]
  | 1, 1 => !![-(G * Mp (x 0) / x 1 ^ 2) - 2 * G * M (x 0) / x 1 ^ 3 +
                6 * G ^ 2 * M (x 0) ^ 2 / x 1 ^ 4,
                2 * G * M (x 0) / x 1 ^ 3, 0, 0;
              2 * G * M (x 0) / x 1 ^ 3, 0, 0, 0;
              0, 0, -1, 0;
              0, 0, 0, -(Real.sin (x 2) ^ 2)]
  | 1, 2 => !![0, 0, 0, 0; 0, 0, -(1 / x 1 ^ 2), 0; 0, -(1 / x 1 ^ 2), 0, 0; 0, 0, 0, 0]
  | 1, 3 => !![0, 0, 0, 0; 0, 0, 0, -(1 / x 1 ^ 2); 0, 0, 0, 0; 0, -(1 / x 1 ^ 2), 0, 0]
  | 2, 0 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(2 * x 1 * Real.sin (x 2) * Real.cos (x 2))]
  | 2, 1 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
      0, 0, 0, -(2 * x 1 * fVaidya G (M (x 0)) (x 1) * Real.sin (x 2) * Real.cos (x 2))]
  | 2, 2 => Matrix.diagonal ![0, 0, 0, Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2]
  | 2, 3 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(1 / Real.sin (x 2) ^ 2);
      0, 0, -(1 / Real.sin (x 2) ^ 2), 0]
  | _, _ => 0

/-- Coordinate partial derivatives `d_p (einstein4 ... mu nu)` of the `4D` Vaidya tensor. -/
noncomputable def deinsteinVaidya4 (G : ℝ) (Mp Mpp : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 0, 0 => 2 * G * Mpp (x 0) / x 1 ^ 2
  | 1, 0, 0 => -(4 * G * Mp (x 0) / x 1 ^ 3)
  | _, _, _ => 0

/-- Vaidya outgoing/ingoing pure null radiation stress-energy tensor `T^{null}_{mu nu} = (M'(v) / (4 pi r^2)) l_mu l_nu`. -/
noncomputable def T_nullVaidya (Mp r : ℝ) (mu nu : Fin 4) : ℝ :=
  if mu = 0 ∧ nu = 0 then Mp / (4 * Real.pi * r ^ 2) else 0

/-- Null radiation covector `l_mu = partial_mu v = (1, 0, 0, 0)` of the Vaidya metric. -/
def lNullVaidya : Fin 4 → ℝ := ![1, 0, 0, 0]

private lemma gVaidya4_mul_inv {G : ℝ} {M : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    gVaidya4 G M x * gVaidya4Inv G M x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gVaidya4, gVaidya4Inv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    (try field_simp [hx1, hs])

private lemma koszul4_gVaidya4_eq {G : ℝ} {M Mp : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) (lam mu nu : Fin 4) :
    koszul4 (gVaidya4Inv G M x) (dgVaidya4 G M Mp x) lam mu nu =
      gammaVaidya4 G M Mp x lam mu nu := by
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [koszul4, Fin.sum_univ_four, gVaidya4Inv, dgVaidya4, gammaVaidya4, fVaidya] <;>
    field_simp [hx1, hs]

private lemma dgVaidya4_hasDerivAt {G : ℝ} {M Mp : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hM : HasDerivAt M (Mp (x 0)) (x 0)) (mu a b : Fin 4) :
    HasDerivAt (fun s => gVaidya4 G M (update4 x mu s) a b)
      (dgVaidya4 G M Mp x mu a b) (x mu) := by
  have h00_v : HasDerivAt (fun v => 2 * G * M v / x 1) (2 * G * Mp (x 0) / x 1) (x 0) := by
    refine ((hM.const_mul (2 * G)).div_const (x 1)).congr_deriv ?_; ring
  have h00_r : HasDerivAt (fun r => 2 * G * M (x 0) / r)
      (-(2 * G * M (x 0) / x 1 ^ 2)) (x 1) := by
    refine ((hasDerivAt_const (x 1) (2 * G * M (x 0))).fun_div (hasDerivAt_id' (x 1))
      hx1).congr_deriv ?_; ring
  have hr2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 1) (x 1) := by
    refine ((hasDerivAt_id' (x 1)).fun_pow 2).congr_deriv ?_; ring
  have hr2s2 : HasDerivAt (fun r : ℝ => r ^ 2 * Real.sin (x 2) ^ 2)
      (2 * x 1 * Real.sin (x 2) ^ 2) (x 1) := by
    refine (((hasDerivAt_id' (x 1)).fun_pow 2).mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
  have hth : HasDerivAt (fun θ => x 1 ^ 2 * Real.sin θ ^ 2)
      (2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
      refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_; ring
    refine (hs2.const_mul (x 1 ^ 2)).congr_deriv ?_; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    fin_cases a <;> fin_cases b <;>
    simp [gVaidya4, dgVaidya4, fVaidya, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | exact h00_v
      | exact h00_r
      | exact hr2
      | exact hr2s2
      | exact hth

private lemma dgammaVaidya4_hasDerivAt_q0 {G : ℝ} {M Mp Mpp : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hM : HasDerivAt M (Mp (x 0)) (x 0)) (hMp : HasDerivAt Mp (Mpp (x 0)) (x 0))
    (lam a b : Fin 4) :
    HasDerivAt (fun s => gammaVaidya4 G M Mp (update4 x 0 s) lam a b)
      (dgammaVaidya4 G M Mp Mpp x 0 lam a b) (x 0) := by
  have h_v_000 : HasDerivAt (fun v => G * M v / x 1 ^ 2) (G * Mp (x 0) / x 1 ^ 2) (x 0) := by
    refine ((hM.const_mul G).div_const (x 1 ^ 2)).congr_deriv ?_; ring
  have h_v_100 : HasDerivAt (fun v => G * Mp v / x 1 + (1 - 2 * G * M v / x 1) * G * M v / x 1 ^ 2)
      (G * Mpp (x 0) / x 1 + (1 - 2 * G * M (x 0) / x 1) * G * Mp (x 0) / x 1 ^ 2 -
        2 * G ^ 2 * M (x 0) * Mp (x 0) / x 1 ^ 3) (x 0) := by
    have heq : (fun v => G * Mp v / x 1 + (1 - 2 * G * M v / x 1) * G * M v / x 1 ^ 2) =
        fun v => G * Mp v / x 1 + (1 - 2 * G * M v / x 1) * (G * M v / x 1 ^ 2) := by ext v; ring
    have h1 := (hMp.const_mul G).div_const (x 1)
    have hf : HasDerivAt (fun v => 1 - 2 * G * M v / x 1) (-(2 * G * Mp (x 0) / x 1)) (x 0) := by
      refine (((hM.const_mul (2 * G)).div_const (x 1)).const_sub 1).congr_deriv ?_; ring
    rw [heq]
    refine (h1.add (hf.mul h_v_000)).congr_deriv ?_; ring
  have h_v_101 : HasDerivAt (fun v => -(G * M v / x 1 ^ 2)) (-(G * Mp (x 0) / x 1 ^ 2)) (x 0) :=
    h_v_000.neg
  have h_v_122 : HasDerivAt (fun v => -(x 1 * (1 - 2 * G * M v / x 1))) (2 * G * Mp (x 0)) (x 0) := by
    have hd := ((((hM.const_mul (2 * G)).div_const (x 1)).const_sub 1).const_mul (x 1)).neg
    refine hd.congr_deriv ?_
    field_simp [hx1]
  have h_v_133 : HasDerivAt (fun v => -(x 1 * (1 - 2 * G * M v / x 1) * Real.sin (x 2) ^ 2))
      (2 * G * Mp (x 0) * Real.sin (x 2) ^ 2) (x 0) := by
    have heq : (fun v => -(x 1 * (1 - 2 * G * M v / x 1) * Real.sin (x 2) ^ 2)) =
        fun v => -(x 1 * (1 - 2 * G * M v / x 1)) * Real.sin (x 2) ^ 2 := by ext v; ring
    rw [heq]
    exact h_v_122.mul_const (Real.sin (x 2) ^ 2)
  fin_cases lam <;> fin_cases a <;> fin_cases b <;>
    simp [gammaVaidya4, dgammaVaidya4, fVaidya, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | (refine h_v_000.congr_deriv ?_; ring)
      | (refine h_v_100.congr_deriv ?_; ring)
      | (refine h_v_101.congr_deriv ?_; ring)
      | (refine h_v_122.congr_deriv ?_; ring)
      | (refine h_v_133.congr_deriv ?_; ring)

private lemma dgammaVaidya4_hasDerivAt_q1 {G : ℝ} {M Mp Mpp : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (lam a b : Fin 4) :
    HasDerivAt (fun s => gammaVaidya4 G M Mp (update4 x 1 s) lam a b)
      (dgammaVaidya4 G M Mp Mpp x 1 lam a b) (x 1) := by
  have hinv_r : ∀ c : ℝ, HasDerivAt (fun r : ℝ => c / r) (-(c / x 1 ^ 2)) (x 1) := fun c => by
    have hd := (hasDerivAt_const (x 1) c).fun_div (hasDerivAt_id' (x 1)) hx1
    refine hd.congr_deriv ?_; ring
  have hinv_s : HasDerivAt (fun r : ℝ => r⁻¹) (-(x 1 ^ 2)⁻¹) (x 1) := by
    simpa [one_div] using hinv_r 1
  have hinv_r2 : ∀ c : ℝ, HasDerivAt (fun r : ℝ => c / r ^ 2) (-(2 * c / x 1 ^ 3)) (x 1) := fun c => by
    have hd := (hasDerivAt_const (x 1) c).fun_div ((hasDerivAt_id' (x 1)).fun_pow 2) (pow_ne_zero 2 hx1)
    refine hd.congr_deriv ?_
    field_simp [hx1]; ring
  have hinv_r3 : ∀ c : ℝ, HasDerivAt (fun r : ℝ => c / r ^ 3) (-(3 * c / x 1 ^ 4)) (x 1) := fun c => by
    have hd := (hasDerivAt_const (x 1) c).fun_div ((hasDerivAt_id' (x 1)).fun_pow 3) (pow_ne_zero 3 hx1)
    refine hd.congr_deriv ?_
    field_simp [hx1]; ring
  have h_r_022 : HasDerivAt (fun r => -r) (-1) (x 1) := (hasDerivAt_id' (x 1)).neg
  have h_r_033 : HasDerivAt (fun r => -(r * Real.sin (x 2) ^ 2)) (-Real.sin (x 2) ^ 2) (x 1) := by
    refine ((hasDerivAt_id' (x 1)).mul_const (Real.sin (x 2) ^ 2)).neg.congr_deriv ?_; ring
  have h_r_100 : HasDerivAt (fun r => G * Mp (x 0) / r + (1 - 2 * G * M (x 0) / r) * G * M (x 0) / r ^ 2)
      (-(G * Mp (x 0) / x 1 ^ 2) - 2 * G * M (x 0) / x 1 ^ 3 +
        6 * G ^ 2 * M (x 0) ^ 2 / x 1 ^ 4) (x 1) := by
    have heq : (fun r => G * Mp (x 0) / r + (1 - 2 * G * M (x 0) / r) * G * M (x 0) / r ^ 2) =
        fun r => G * Mp (x 0) / r + G * M (x 0) / r ^ 2 - 2 * G ^ 2 * M (x 0) ^ 2 / r ^ 3 := by
      ext r; ring
    rw [heq]
    refine (((hinv_r (G * Mp (x 0))).add (hinv_r2 (G * M (x 0)))).sub
      (hinv_r3 (2 * G ^ 2 * M (x 0) ^ 2))).congr_deriv ?_; ring
  have h_r_122 : HasDerivAt (fun r => -(r * (1 - 2 * G * M (x 0) / r))) (-1) (x 1) := by
    have hd : HasDerivAt (fun r => -r + 2 * G * M (x 0)) (-1) (x 1) :=
      (hasDerivAt_id' (x 1)).neg.add_const (2 * G * M (x 0))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx1] with r hr0
    first | (field_simp [hr0]; done) | (field_simp [hr0]; ring)
  have h_r_133 : HasDerivAt (fun r => -(r * (1 - 2 * G * M (x 0) / r) * Real.sin (x 2) ^ 2))
      (-(Real.sin (x 2) ^ 2)) (x 1) := by
    have heq : (fun r => -(r * (1 - 2 * G * M (x 0) / r) * Real.sin (x 2) ^ 2)) =
        fun r => -(r * (1 - 2 * G * M (x 0) / r)) * Real.sin (x 2) ^ 2 := by ext r; ring
    rw [heq]
    refine (h_r_122.mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
  fin_cases lam <;> fin_cases a <;> fin_cases b <;>
    simp [gammaVaidya4, dgammaVaidya4, fVaidya, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | (refine (hinv_r2 (G * M (x 0))).congr_deriv ?_; ring)
      | (refine h_r_022.congr_deriv ?_; ring)
      | (refine h_r_033.congr_deriv ?_; ring)
      | (refine h_r_100.congr_deriv ?_; ring)
      | (refine (hinv_r2 (G * M (x 0))).neg.congr_deriv ?_; ring)
      | (refine h_r_122.congr_deriv ?_; ring)
      | (refine h_r_133.congr_deriv ?_; ring)
      | exact hinv_s

private lemma dgammaVaidya4_hasDerivAt_q2 {G : ℝ} {M Mp Mpp : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hs : Real.sin (x 2) ≠ 0) (lam a b : Fin 4) :
    HasDerivAt (fun s => gammaVaidya4 G M Mp (update4 x 2 s) lam a b)
      (dgammaVaidya4 G M Mp Mpp x 2 lam a b) (x 2) := by
  have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_; ring
  have h_t_033 : HasDerivAt (fun θ => -(x 1 * Real.sin θ ^ 2))
      (-(2 * x 1 * Real.sin (x 2) * Real.cos (x 2))) (x 2) := by
    refine (hs2.const_mul (x 1)).neg.congr_deriv ?_; ring
  have h_t_133 : HasDerivAt (fun θ => -(x 1 * (1 - 2 * G * M (x 0) / x 1) * Real.sin θ ^ 2))
      (-(2 * x 1 * (1 - 2 * G * M (x 0) / x 1) * Real.sin (x 2) * Real.cos (x 2))) (x 2) := by
    refine (hs2.const_mul (x 1 * (1 - 2 * G * M (x 0) / x 1))).neg.congr_deriv ?_; ring
  have h_t_233 : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    refine ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg.congr_deriv ?_; ring
  have hcot : HasDerivAt (fun θ => Real.cos θ / Real.sin θ) (-(1 / Real.sin (x 2) ^ 2)) (x 2) := by
    have hd := (Real.hasDerivAt_cos (x 2)).fun_div (Real.hasDerivAt_sin (x 2)) hs
    refine hd.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq (x 2)
    field_simp [hs]; linarith
  fin_cases lam <;> fin_cases a <;> fin_cases b <;>
    simp [gammaVaidya4, dgammaVaidya4, fVaidya, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | (refine h_t_033.congr_deriv ?_; ring)
      | (refine h_t_133.congr_deriv ?_; ring)
      | (refine h_t_233.congr_deriv ?_; ring)
      | (refine hcot.congr_deriv ?_; ring)

private lemma dgammaVaidya4_hasDerivAt {G : ℝ} {M Mp Mpp : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (hM : HasDerivAt M (Mp (x 0)) (x 0)) (hMp : HasDerivAt Mp (Mpp (x 0)) (x 0))
    (q lam a b : Fin 4) :
    HasDerivAt (fun s => gammaVaidya4 G M Mp (update4 x q s) lam a b)
      (dgammaVaidya4 G M Mp Mpp x q lam a b) (x q) := by
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · exact dgammaVaidya4_hasDerivAt_q0 hx1 hM hMp lam a b
  · exact dgammaVaidya4_hasDerivAt_q1 hx1 lam a b
  · exact dgammaVaidya4_hasDerivAt_q2 hs lam a b
  · fin_cases lam <;> fin_cases a <;> fin_cases b <;>
      simp [gammaVaidya4, dgammaVaidya4, fVaidya, update4] <;>
      exact hasDerivAt_const _ _

set_option maxHeartbeats 800000 in
private lemma einstein4_gVaidya4_laws {G : ℝ} {M Mp Mpp : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx1 : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (_hM : HasDerivAt M (Mp (x 0)) (x 0)) (hMp : HasDerivAt Mp (Mpp (x 0)) (x 0)) :
    (∀ mu nu : Fin 4,
      einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
          (dgammaVaidya4 G M Mp Mpp x) mu nu =
        8 * Real.pi * G * T_nullVaidya (Mp (x 0)) (x 1) mu nu) ∧
    ricciScalar4 (gVaidya4Inv G M x)
      (ricci4 (gammaVaidya4 G M Mp x) (dgammaVaidya4 G M Mp Mpp x)) = 0 ∧
    (∑ a : Fin 4, ∑ b : Fin 4, gVaidya4Inv G M x a b * lNullVaidya a * lNullVaidya b = 0) ∧
    (∀ p mu nu : Fin 4,
      HasDerivAt (fun s =>
        let y := update4 x p s
        einstein4 (gVaidya4 G M y) (gVaidya4Inv G M y) (gammaVaidya4 G M Mp y)
          (dgammaVaidya4 G M Mp Mpp y) mu nu)
        (deinsteinVaidya4 G Mp Mpp x p mu nu) (x p)) ∧
    (∀ nu : Fin 4,
      divCov2Down4 (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
        (einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
          (dgammaVaidya4 G M Mp Mpp x))
        (deinsteinVaidya4 G Mp Mpp x) nu = 0) := by
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith
  have hRic : ∀ mu nu : Fin 4,
      ricci4 (gammaVaidya4 G M Mp x) (dgammaVaidya4 G M Mp Mpp x) mu nu =
        if mu = 0 ∧ nu = 0 then 2 * G * Mp (x 0) / x 1 ^ 2 else 0 := by
    intro mu nu
    fin_cases mu <;> fin_cases nu <;>
      simp only [ricci4, Fin.sum_univ_four, gammaVaidya4, dgammaVaidya4, fVaidya, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply] <;>
      simp <;>
      (try field_simp [hx1, hs]) <;> (try rw [hcos]) <;> (try ring)
  have hRsc : ricciScalar4 (gVaidya4Inv G M x)
      (ricci4 (gammaVaidya4 G M Mp x) (dgammaVaidya4 G M Mp Mpp x)) = 0 := by
    simp [ricciScalar4, Fin.sum_univ_four, gVaidya4Inv, hRic]
  have hEin : ∀ mu nu : Fin 4,
      einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
          (dgammaVaidya4 G M Mp Mpp x) mu nu =
        if mu = 0 ∧ nu = 0 then 2 * G * Mp (x 0) / x 1 ^ 2 else 0 := by
    intro mu nu
    simp [einstein4, hRic, hRsc]
  have hEin_T : ∀ mu nu : Fin 4,
      einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
          (dgammaVaidya4 G M Mp Mpp x) mu nu =
        8 * Real.pi * G * T_nullVaidya (Mp (x 0)) (x 1) mu nu := by
    intro mu nu
    rw [hEin mu nu]
    by_cases h00 : mu = 0 ∧ nu = 0
    · rcases h00 with ⟨rfl, rfl⟩
      simp [T_nullVaidya]
      field_simp [Real.pi_ne_zero, hx1]
      ring
    · simp [h00, T_nullVaidya]
  have hnull : ∑ a : Fin 4, ∑ b : Fin 4, gVaidya4Inv G M x a b * lNullVaidya a * lNullVaidya b = 0 := by
    simp [Fin.sum_univ_four, gVaidya4Inv, lNullVaidya]
  have hderiv : ∀ p mu nu : Fin 4,
      HasDerivAt (fun s =>
        let y := update4 x p s
        einstein4 (gVaidya4 G M y) (gVaidya4Inv G M y) (gammaVaidya4 G M Mp y)
          (dgammaVaidya4 G M Mp Mpp y) mu nu)
        (deinsteinVaidya4 G Mp Mpp x p mu nu) (x p) := by
    intro p mu nu
    have heq : ∀ᶠ s in 𝓝 (x p),
        (let y := update4 x p s
        einstein4 (gVaidya4 G M y) (gVaidya4Inv G M y) (gammaVaidya4 G M Mp y)
          (dgammaVaidya4 G M Mp Mpp y) mu nu) =
        if mu = 0 ∧ nu = 0 then 2 * G * Mp (update4 x p s 0) / update4 x p s 1 ^ 2 else 0 := by
      have hcond : ∀ᶠ s in 𝓝 (x p), update4 x p s 1 ≠ 0 ∧ Real.sin (update4 x p s 2) ≠ 0 := by
        rcases fin4_cases p with rfl | rfl | rfl | rfl
        · exact Eventually.of_forall fun _ => ⟨by simpa [update4] using hx1, by simpa [update4] using hs⟩
        · filter_upwards [isOpen_ne.mem_nhds hx1] with s hs_r
          exact ⟨by simpa [update4] using hs_r, by simpa [update4] using hs⟩
        · filter_upwards [(isOpen_ne.preimage Real.continuous_sin).mem_nhds hs] with s hs_s
          exact ⟨by simpa [update4] using hx1, by simpa [update4] using hs_s⟩
        · exact Eventually.of_forall fun _ => ⟨by simpa [update4] using hx1, by simpa [update4] using hs⟩
      filter_upwards [hcond] with s ⟨hr_ne, hs_ne⟩
      have hsc_s : Real.cos (update4 x p s 2) ^ 2 = 1 - Real.sin (update4 x p s 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (update4 x p s 2)]
      simp only [einstein4]
      have hRic_all : ∀ a b : Fin 4, ricci4 (gammaVaidya4 G M Mp (update4 x p s))
            (dgammaVaidya4 G M Mp Mpp (update4 x p s)) a b =
          if a = 0 ∧ b = 0 then 2 * G * Mp (update4 x p s 0) / update4 x p s 1 ^ 2 else 0 := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp only [ricci4, Fin.sum_univ_four, gammaVaidya4, dgammaVaidya4, fVaidya,
            Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            Matrix.zero_apply] <;>
          simp <;>
          (try field_simp [hr_ne, hs_ne]) <;> (try rw [hsc_s]) <;> (try ring)
      have hRsc0 : ricciScalar4 (gVaidya4Inv G M (update4 x p s))
            (ricci4 (gammaVaidya4 G M Mp (update4 x p s))
              (dgammaVaidya4 G M Mp Mpp (update4 x p s))) = 0 := by
        simp [ricciScalar4, Fin.sum_univ_four, gVaidya4Inv, hRic_all]
      rw [hRic_all mu nu, hRsc0]
      split_ifs <;> ring
    have h00_der : HasDerivAt
        (fun s => if mu = 0 ∧ nu = 0 then 2 * G * Mp (update4 x p s 0) / update4 x p s 1 ^ 2 else 0)
        (deinsteinVaidya4 G Mp Mpp x p mu nu) (x p) := by
      by_cases h00 : mu = 0 ∧ nu = 0
      · rcases h00 with ⟨rfl, rfl⟩
        rcases fin4_cases p with rfl | rfl | rfl | rfl
        · have hd : HasDerivAt (fun s : ℝ => 2 * G * Mp s / x 1 ^ 2)
              (2 * G * Mpp (x 0) / x 1 ^ 2) (x 0) := by
            refine ((hMp.const_mul (2 * G)).div_const (x 1 ^ 2)).congr_deriv ?_; ring
          simpa [deinsteinVaidya4, update4] using hd
        · have hd : HasDerivAt (fun s : ℝ => 2 * G * Mp (x 0) / s ^ 2)
              (-(4 * G * Mp (x 0) / x 1 ^ 3)) (x 1) := by
            have hd0 := (hasDerivAt_const (x 1) (2 * G * Mp (x 0))).fun_div
              ((hasDerivAt_id' (x 1)).fun_pow 2) (pow_ne_zero 2 hx1)
            refine hd0.congr_deriv ?_
            first | (field_simp [hx1]; done) | (field_simp [hx1]; ring)
          simpa [deinsteinVaidya4, update4] using hd
        · simpa [deinsteinVaidya4, update4] using hasDerivAt_const (x 2) (2 * G * Mp (x 0) / x 1 ^ 2)
        · simpa [deinsteinVaidya4, update4] using hasDerivAt_const (x 3) (2 * G * Mp (x 0) / x 1 ^ 2)
      · have heq0 : (fun s : ℝ => if mu = 0 ∧ nu = 0 then 2 * G * Mp (update4 x p s 0) / update4 x p s 1 ^ 2 else 0) =
            fun _ => 0 := by ext s; simp [h00]
        have hd0 : deinsteinVaidya4 G Mp Mpp x p mu nu = 0 := by
          fin_cases p <;> fin_cases mu <;> fin_cases nu <;> simp_all [deinsteinVaidya4]
        rw [heq0, hd0]
        exact hasDerivAt_const _ _
    exact h00_der.congr_of_eventuallyEq heq
  have hBianchi : ∀ nu : Fin 4,
      divCov2Down4 (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
        (einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
          (dgammaVaidya4 G M Mp Mpp x))
        (deinsteinVaidya4 G Mp Mpp x) nu = 0 := by
    intro nu
    simp only [divCov2Down4, covDeriv2Down4, hEin]
    fin_cases nu <;>
      simp [Fin.sum_univ_four, gVaidya4Inv, gammaVaidya4, deinsteinVaidya4, fVaidya]
    all_goals first | (field_simp [hx1, hs]; done) | (field_simp [hx1, hs]; ring)
  exact ⟨hEin_T, hRsc, hnull, hderiv, hBianchi⟩

/-! ### §5.3 `4D` Nonlinear Exact `pp`-Wave (`ds^2 = H(u, x, y) du^2 + 2 du dv + dx^2 + dy^2`) -/

/-- `4D` nonlinear exact `pp`-wave metric in Brinkmann coordinates `(u, v, x, y)`. -/
def gPPWave4 (H : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![H x, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Exact inverse of `gPPWave4 H x` for ANY `H x : R`. -/
def gPPWave4Inv (H : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, -H x, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Coordinate partial derivatives `d_mu (gPPWave4 H)_{alpha beta}` from `(Hu, Hx, Hy)`. -/
def dgPPWave4 (Hu Hx Hy : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![Hu x, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1 => 0
  | 2 => !![Hx x, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3 => !![Hy x, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Closed-form Christoffel symbols `gammaPPWave4` of the `4D` nonlinear `pp`-wave metric. -/
noncomputable def gammaPPWave4 (Hu Hx Hy : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 0
  | 1 => !![Hu x / 2, 0, Hx x / 2, Hy x / 2;
            0, 0, 0, 0;
            Hx x / 2, 0, 0, 0;
            Hy x / 2, 0, 0, 0]
  | 2 => !![-(Hx x / 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3 => !![-(Hy x / 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Coordinate partial derivatives `d_alpha (gammaPPWave4)^lam_{mu nu}` from 2nd partials of `H`. -/
noncomputable def dgammaPPWave4 (Huu Hux Huy Hxx Hxy Hyy : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 1 => !![Huu x / 2, 0, Hux x / 2, Huy x / 2; 0, 0, 0, 0; Hux x / 2, 0, 0, 0; Huy x / 2, 0, 0, 0]
  | 0, 2 => !![-(Hux x / 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 0, 3 => !![-(Huy x / 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 2, 1 => !![Hux x / 2, 0, Hxx x / 2, Hxy x / 2; 0, 0, 0, 0; Hxx x / 2, 0, 0, 0; Hxy x / 2, 0, 0, 0]
  | 2, 2 => !![-(Hxx x / 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 2, 3 => !![-(Hxy x / 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3, 1 => !![Huy x / 2, 0, Hxy x / 2, Hyy x / 2; 0, 0, 0, 0; Hxy x / 2, 0, 0, 0; Hyy x / 2, 0, 0, 0]
  | 3, 2 => !![-(Hxy x / 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3, 3 => !![-(Hyy x / 2), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | _, _ => 0

/-- Exact quadratic harmonic `pp`-wave profile `H(u, x, y) = f(u)(x^2 - y^2) + g(u)(2 x y)`. -/
def H_ppQuad (f g : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  f (x 0) * (x 2 ^ 2 - x 3 ^ 2) + g (x 0) * (2 * x 2 * x 3)

private lemma gPPWave4_mul_inv (H : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    gPPWave4 H x * gPPWave4Inv H x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gPPWave4, gPPWave4Inv, Matrix.mul_apply, Fin.sum_univ_four]

private lemma koszul4_gPPWave4_eq (H Hu Hx Hy : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (lam mu nu : Fin 4) :
    koszul4 (gPPWave4Inv H x) (dgPPWave4 Hu Hx Hy x) lam mu nu =
      gammaPPWave4 Hu Hx Hy x lam mu nu := by
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [koszul4, Fin.sum_univ_four, gPPWave4Inv, dgPPWave4, gammaPPWave4] <;>
    ring

private lemma dgPPWave4_hasDerivAt {H Hu Hx Hy : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hHu : HasDerivAt (fun s => H (update4 x 0 s)) (Hu x) (x 0))
    (hHv : ∀ s : ℝ, H (update4 x 1 s) = H x)
    (hHx : HasDerivAt (fun s => H (update4 x 2 s)) (Hx x) (x 2))
    (hHy : HasDerivAt (fun s => H (update4 x 3 s)) (Hy x) (x 3))
    (mu a b : Fin 4) :
    HasDerivAt (fun s => gPPWave4 H (update4 x mu s) a b)
      (dgPPWave4 Hu Hx Hy x mu a b) (x mu) := by
  rcases fin4_cases mu with rfl | rfl | rfl | rfl
  · fin_cases a <;> fin_cases b <;> simp [gPPWave4, dgPPWave4] <;>
      first | exact hasDerivAt_const _ _ | exact hHu
  · fin_cases a <;> fin_cases b <;> simp [gPPWave4, dgPPWave4, hHv] <;>
      exact hasDerivAt_const _ _
  · fin_cases a <;> fin_cases b <;> simp [gPPWave4, dgPPWave4] <;>
      first | exact hasDerivAt_const _ _ | exact hHx
  · fin_cases a <;> fin_cases b <;> simp [gPPWave4, dgPPWave4] <;>
      first | exact hasDerivAt_const _ _ | exact hHy

private lemma dgammaPPWave4_hasDerivAt
    {Hu Hx Hy Huu Hux Huy Hxx Hxy Hyy : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hHuu : HasDerivAt (fun s => Hu (update4 x 0 s)) (Huu x) (x 0))
    (hHux0 : HasDerivAt (fun s => Hx (update4 x 0 s)) (Hux x) (x 0))
    (hHuy0 : HasDerivAt (fun s => Hy (update4 x 0 s)) (Huy x) (x 0))
    (hv_u : ∀ s : ℝ, Hu (update4 x 1 s) = Hu x)
    (hv_x : ∀ s : ℝ, Hx (update4 x 1 s) = Hx x)
    (hv_y : ∀ s : ℝ, Hy (update4 x 1 s) = Hy x)
    (hHux2 : HasDerivAt (fun s => Hu (update4 x 2 s)) (Hux x) (x 2))
    (hHxx : HasDerivAt (fun s => Hx (update4 x 2 s)) (Hxx x) (x 2))
    (hHxy2 : HasDerivAt (fun s => Hy (update4 x 2 s)) (Hxy x) (x 2))
    (hHuy3 : HasDerivAt (fun s => Hu (update4 x 3 s)) (Huy x) (x 3))
    (hHxy3 : HasDerivAt (fun s => Hx (update4 x 3 s)) (Hxy x) (x 3))
    (hHyy : HasDerivAt (fun s => Hy (update4 x 3 s)) (Hyy x) (x 3))
    (q lam a b : Fin 4) :
    HasDerivAt (fun s => gammaPPWave4 Hu Hx Hy (update4 x q s) lam a b)
      (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x q lam a b) (x q) := by
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · fin_cases lam <;> fin_cases a <;> fin_cases b <;>
      simp [gammaPPWave4, dgammaPPWave4] <;>
      first
        | exact hasDerivAt_const _ _
        | exact hHuu.div_const 2
        | exact hHux0.div_const 2
        | exact hHuy0.div_const 2
        | exact (hHux0.div_const 2).neg
        | exact (hHuy0.div_const 2).neg
  · fin_cases lam <;> fin_cases a <;> fin_cases b <;>
      simp [gammaPPWave4, dgammaPPWave4, hv_u, hv_x, hv_y] <;>
      exact hasDerivAt_const _ _
  · fin_cases lam <;> fin_cases a <;> fin_cases b <;>
      simp [gammaPPWave4, dgammaPPWave4] <;>
      first
        | exact hasDerivAt_const _ _
        | exact hHux2.div_const 2
        | exact hHxx.div_const 2
        | exact hHxy2.div_const 2
        | exact (hHxx.div_const 2).neg
        | exact (hHxy2.div_const 2).neg
  · fin_cases lam <;> fin_cases a <;> fin_cases b <;>
      simp [gammaPPWave4, dgammaPPWave4] <;>
      first
        | exact hasDerivAt_const _ _
        | exact hHuy3.div_const 2
        | exact hHxy3.div_const 2
        | exact hHyy.div_const 2
        | exact (hHxy3.div_const 2).neg
        | exact (hHyy.div_const 2).neg

set_option maxHeartbeats 800000 in
private lemma einstein4_gPPWave4_laws
    (H Hu Hx Hy Huu Hux Huy Hxx Hxy Hyy : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    (∀ mu nu : Fin 4,
      einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu =
        if mu = 0 ∧ nu = 0 then -(1 / 2 : ℝ) * (Hxx x + Hyy x) else 0) ∧
    ((∀ mu nu : Fin 4,
      einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
        (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu = 0) ↔ Hxx x + Hyy x = 0) ∧
    ricciScalar4 (gPPWave4Inv H x)
      (ricci4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x)) = 0 ∧
    (∀ (dE : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ p mu nu : Fin 4, (mu ≠ 0 ∨ nu ≠ 0) → dE p mu nu = 0) →
      (∀ mu nu : Fin 4, dE 1 mu nu = 0) →
      ∀ nu : Fin 4,
        divCov2Down4 (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
          (einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
            (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x))
          dE nu = 0) ∧
    kretschmann4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
      (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) = 0 := by
  have hRic : ∀ mu nu : Fin 4,
      ricci4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu =
        if mu = 0 ∧ nu = 0 then -(1 / 2 : ℝ) * (Hxx x + Hyy x) else 0 := by
    intro mu nu
    fin_cases mu <;> fin_cases nu <;>
      simp [ricci4, Fin.sum_univ_four, gammaPPWave4, dgammaPPWave4]
    ring
  have hRsc : ricciScalar4 (gPPWave4Inv H x)
      (ricci4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x)) = 0 := by
    simp [ricciScalar4, Fin.sum_univ_four, gPPWave4Inv, hRic]
  have hEin : ∀ mu nu : Fin 4,
      einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu =
        if mu = 0 ∧ nu = 0 then -(1 / 2 : ℝ) * (Hxx x + Hyy x) else 0 := by
    intro mu nu
    simp [einstein4, hRic, hRsc]
  have hiff : (∀ mu nu : Fin 4,
      einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
        (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu = 0) ↔ Hxx x + Hyy x = 0 := by
    constructor
    · intro h
      have h00 := h 0 0
      rw [hEin 0 0] at h00
      simp only [and_self, ↓reduceIte] at h00
      linarith
    · intro hsum mu nu
      rw [hEin mu nu]
      split_ifs with h00
      · rw [hsum, mul_zero]
      · rfl
  have hBianchi_fn : ∀ (gInv0 : Matrix (Fin 4) (Fin 4) ℝ),
      gInv0 0 0 = 0 → gInv0 2 0 = 0 → gInv0 3 0 = 0 →
      ∀ (dE : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ p mu nu : Fin 4, (mu ≠ 0 ∨ nu ≠ 0) → dE p mu nu = 0) →
        (∀ mu nu : Fin 4, dE 1 mu nu = 0) →
        ∀ nu : Fin 4,
          divCov2Down4 gInv0 (gammaPPWave4 Hu Hx Hy x)
            (einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
              (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x))
            dE nu = 0 := by
    intro gInv0 h00 h20 h30 dE hdE_off hdE1 nu
    fin_cases nu <;>
      simp [divCov2Down4, covDeriv2Down4, Fin.sum_univ_four, gammaPPWave4, hEin,
        h00, h20, h30, hdE_off, hdE1]
  have hKret : kretschmann4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
      (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) = 0 := by
    have hgInv_sym : ∀ i j : Fin 4, gPPWave4Inv H x i j = gPPWave4Inv H x j i := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [gPPWave4Inv]
    rw [kretschmann4_eq_upper_tri _ _ _ _ hgInv_sym]
    have h_rd_01 : ∀ a b : Fin 4,
        riemannDown4 (gPPWave4 H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) a b 0 1 = 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [riemannDown4, riemann4, Fin.sum_univ_four, gPPWave4, gammaPPWave4, dgammaPPWave4]
    have h_rd_12 : ∀ a b : Fin 4,
        riemannDown4 (gPPWave4 H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) a b 1 2 = 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [riemannDown4, riemann4, Fin.sum_univ_four, gPPWave4, gammaPPWave4, dgammaPPWave4]
    have h_rd_13 : ∀ a b : Fin 4,
        riemannDown4 (gPPWave4 H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) a b 1 3 = 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [riemannDown4, riemann4, Fin.sum_univ_four, gPPWave4, gammaPPWave4, dgammaPPWave4]
    have h_rd_23 : ∀ a b : Fin 4,
        riemannDown4 (gPPWave4 H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) a b 2 3 = 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [riemannDown4, riemann4, Fin.sum_univ_four, gPPWave4, gammaPPWave4, dgammaPPWave4]
    have h_ru_02 : ∀ a b : Fin 4,
        riemannUp4 (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) a b 0 2 = 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [riemannUp4, riemann4, Fin.sum_univ_four, gPPWave4Inv, gammaPPWave4, dgammaPPWave4]
    have h_ru_03 : ∀ a b : Fin 4,
        riemannUp4 (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) a b 0 3 = 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [riemannUp4, riemann4, Fin.sum_univ_four, gPPWave4Inv, gammaPPWave4, dgammaPPWave4]
    simp [h_rd_01, h_rd_12, h_rd_13, h_rd_23, h_ru_02, h_ru_03]
  refine ⟨hEin, hiff, hRsc, ?_, hKret⟩
  exact hBianchi_fn (gPPWave4Inv H x) rfl rfl rfl

private lemma H_ppQuad_laws (f f' f'' g g' g'' : ℝ → ℝ) (x : Fin 4 → ℝ)
    (hf1 : HasDerivAt f (f' (x 0)) (x 0)) (hf2 : HasDerivAt f' (f'' (x 0)) (x 0))
    (hg1 : HasDerivAt g (g' (x 0)) (x 0)) (hg2 : HasDerivAt g' (g'' (x 0)) (x 0)) :
    let H := H_ppQuad f g
    let Hu : (Fin 4 → ℝ) → ℝ := fun y => f' (y 0) * (y 2 ^ 2 - y 3 ^ 2) + g' (y 0) * (2 * y 2 * y 3)
    let Hx : (Fin 4 → ℝ) → ℝ := fun y => 2 * f (y 0) * y 2 + 2 * g (y 0) * y 3
    let Hy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f (y 0) * y 3) + 2 * g (y 0) * y 2
    let Huu : (Fin 4 → ℝ) → ℝ := fun y => f'' (y 0) * (y 2 ^ 2 - y 3 ^ 2) + g'' (y 0) * (2 * y 2 * y 3)
    let Hux : (Fin 4 → ℝ) → ℝ := fun y => 2 * f' (y 0) * y 2 + 2 * g' (y 0) * y 3
    let Huy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f' (y 0) * y 3) + 2 * g' (y 0) * y 2
    let Hxx : (Fin 4 → ℝ) → ℝ := fun y => 2 * f (y 0)
    let Hxy : (Fin 4 → ℝ) → ℝ := fun y => 2 * g (y 0)
    let Hyy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f (y 0))
    (∀ mu a b : Fin 4, HasDerivAt (fun s => gPPWave4 H (update4 x mu s) a b)
      (dgPPWave4 Hu Hx Hy x mu a b) (x mu)) ∧
    (∀ q lam a b : Fin 4, HasDerivAt (fun s => gammaPPWave4 Hu Hx Hy (update4 x q s) lam a b)
      (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x q lam a b) (x q)) ∧
    (∀ mu nu : Fin 4,
      einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
        (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu = 0) ∧
    kretschmann4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
      (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) = 0 ∧
    riemann4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) 1 2 0 2 = -(f (x 0)) ∧
    riemann4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) 1 2 0 3 = -(g (x 0)) := by
  intro H Hu Hx Hy Huu Hux Huy Hxx Hxy Hyy
  have hHu : HasDerivAt (fun s => H (update4 x 0 s)) (Hu x) (x 0) := by
    have heq : (fun s => H (update4 x 0 s)) =
        fun s => f s * (x 2 ^ 2 - x 3 ^ 2) + g s * (2 * x 2 * x 3) := by
      ext s; simp [H, H_ppQuad, update4]
    rw [heq]
    exact (hf1.mul_const (x 2 ^ 2 - x 3 ^ 2)).add (hg1.mul_const (2 * x 2 * x 3))
  have hHx : HasDerivAt (fun s => H (update4 x 2 s)) (Hx x) (x 2) := by
    have heq : (fun s => H (update4 x 2 s)) =
        fun s => f (x 0) * (s ^ 2 - x 3 ^ 2) + g (x 0) * (2 * s * x 3) := by
      ext s; simp [H, H_ppQuad, update4]
    rw [heq]
    have hx2 : HasDerivAt (fun s : ℝ => s ^ 2 - x 3 ^ 2) (2 * x 2) (x 2) := by
      refine (((hasDerivAt_id' (x 2)).fun_pow 2).sub_const (x 3 ^ 2)).congr_deriv ?_; ring
    have hxy : HasDerivAt (fun s : ℝ => 2 * s * x 3) (2 * x 3) (x 2) := by
      refine (((hasDerivAt_id' (x 2)).const_mul 2).mul_const (x 3)).congr_deriv ?_; ring
    refine ((hx2.const_mul (f (x 0))).add (hxy.const_mul (g (x 0)))).congr_deriv ?_
    dsimp [Hx]; ring
  have hHy : HasDerivAt (fun s => H (update4 x 3 s)) (Hy x) (x 3) := by
    have heq : (fun s => H (update4 x 3 s)) =
        fun s => f (x 0) * (x 2 ^ 2 - s ^ 2) + g (x 0) * (2 * x 2 * s) := by
      ext s; simp [H, H_ppQuad, update4]
    rw [heq]
    have hy2 : HasDerivAt (fun s : ℝ => x 2 ^ 2 - s ^ 2) (-(2 * x 3)) (x 3) := by
      refine (((hasDerivAt_id' (x 3)).fun_pow 2).const_sub (x 2 ^ 2)).congr_deriv ?_; ring
    have hxy : HasDerivAt (fun s : ℝ => 2 * x 2 * s) (2 * x 2) (x 3) := by
      refine ((hasDerivAt_id' (x 3)).const_mul (2 * x 2)).congr_deriv ?_; ring
    refine ((hy2.const_mul (f (x 0))).add (hxy.const_mul (g (x 0)))).congr_deriv ?_
    dsimp [Hy]; ring
  have hdg := dgPPWave4_hasDerivAt hHu (fun _ => by simp [H, H_ppQuad, update4]) hHx hHy
  have hHuu : HasDerivAt (fun s => Hu (update4 x 0 s)) (Huu x) (x 0) := by
    have heq : (fun s => Hu (update4 x 0 s)) =
        fun s => f' s * (x 2 ^ 2 - x 3 ^ 2) + g' s * (2 * x 2 * x 3) := by
      ext s; simp [Hu, update4]
    rw [heq]
    exact (hf2.mul_const (x 2 ^ 2 - x 3 ^ 2)).add (hg2.mul_const (2 * x 2 * x 3))
  have hHux0 : HasDerivAt (fun s => Hx (update4 x 0 s)) (Hux x) (x 0) := by
    have heq : (fun s => Hx (update4 x 0 s)) =
        fun s => 2 * f s * x 2 + 2 * g s * x 3 := by
      ext s; simp [Hx, update4]
    rw [heq]
    exact ((hf1.const_mul 2).mul_const (x 2)).add ((hg1.const_mul 2).mul_const (x 3))
  have hHuy0 : HasDerivAt (fun s => Hy (update4 x 0 s)) (Huy x) (x 0) := by
    have heq : (fun s => Hy (update4 x 0 s)) =
        fun s => -(2 * f s * x 3) + 2 * g s * x 2 := by
      ext s; simp [Hy, update4]
    rw [heq]
    exact (((hf1.const_mul 2).mul_const (x 3)).neg).add ((hg1.const_mul 2).mul_const (x 2))
  have hHux2 : HasDerivAt (fun s => Hu (update4 x 2 s)) (Hux x) (x 2) := by
    have heq : (fun s => Hu (update4 x 2 s)) =
        fun s => f' (x 0) * (s ^ 2 - x 3 ^ 2) + g' (x 0) * (2 * s * x 3) := by
      ext s; simp [Hu, update4]
    rw [heq]
    have hx2 : HasDerivAt (fun s : ℝ => s ^ 2 - x 3 ^ 2) (2 * x 2) (x 2) := by
      refine (((hasDerivAt_id' (x 2)).fun_pow 2).sub_const (x 3 ^ 2)).congr_deriv ?_; ring
    have hxy : HasDerivAt (fun s : ℝ => 2 * s * x 3) (2 * x 3) (x 2) := by
      refine (((hasDerivAt_id' (x 2)).const_mul 2).mul_const (x 3)).congr_deriv ?_; ring
    refine ((hx2.const_mul (f' (x 0))).add (hxy.const_mul (g' (x 0)))).congr_deriv ?_
    dsimp [Hux]; ring
  have hHxx : HasDerivAt (fun s => Hx (update4 x 2 s)) (Hxx x) (x 2) := by
    have heq : (fun s => Hx (update4 x 2 s)) =
        fun s => 2 * f (x 0) * s + 2 * g (x 0) * x 3 := by
      ext s; simp [Hx, update4]
    rw [heq]
    refine (((hasDerivAt_id' (x 2)).const_mul (2 * f (x 0))).add
      (hasDerivAt_const (x 2) (2 * g (x 0) * x 3))).congr_deriv ?_
    dsimp [Hxx]; ring
  have hHxy2 : HasDerivAt (fun s => Hy (update4 x 2 s)) (Hxy x) (x 2) := by
    have heq : (fun s => Hy (update4 x 2 s)) =
        fun s => -(2 * f (x 0) * x 3) + 2 * g (x 0) * s := by
      ext s; simp [Hy, update4]
    rw [heq]
    refine ((hasDerivAt_const (x 2) (-(2 * f (x 0) * x 3))).add
      ((hasDerivAt_id' (x 2)).const_mul (2 * g (x 0)))).congr_deriv ?_
    dsimp [Hxy]; ring
  have hHuy3 : HasDerivAt (fun s => Hu (update4 x 3 s)) (Huy x) (x 3) := by
    have heq : (fun s => Hu (update4 x 3 s)) =
        fun s => f' (x 0) * (x 2 ^ 2 - s ^ 2) + g' (x 0) * (2 * x 2 * s) := by
      ext s; simp [Hu, update4]
    rw [heq]
    have hy2 : HasDerivAt (fun s : ℝ => x 2 ^ 2 - s ^ 2) (-(2 * x 3)) (x 3) := by
      refine (((hasDerivAt_id' (x 3)).fun_pow 2).const_sub (x 2 ^ 2)).congr_deriv ?_; ring
    have hxy : HasDerivAt (fun s : ℝ => 2 * x 2 * s) (2 * x 2) (x 3) := by
      refine ((hasDerivAt_id' (x 3)).const_mul (2 * x 2)).congr_deriv ?_; ring
    refine ((hy2.const_mul (f' (x 0))).add (hxy.const_mul (g' (x 0)))).congr_deriv ?_
    dsimp [Huy]; ring
  have hHxy3 : HasDerivAt (fun s => Hx (update4 x 3 s)) (Hxy x) (x 3) := by
    have heq : (fun s => Hx (update4 x 3 s)) =
        fun s => 2 * f (x 0) * x 2 + 2 * g (x 0) * s := by
      ext s; simp [Hx, update4]
    rw [heq]
    refine ((hasDerivAt_const (x 3) (2 * f (x 0) * x 2)).add
      ((hasDerivAt_id' (x 3)).const_mul (2 * g (x 0)))).congr_deriv ?_
    dsimp [Hxy]; ring
  have hHyy : HasDerivAt (fun s => Hy (update4 x 3 s)) (Hyy x) (x 3) := by
    have heq : (fun s => Hy (update4 x 3 s)) =
        fun s => -(2 * f (x 0) * s) + 2 * g (x 0) * x 2 := by
      ext s; simp [Hy, update4]
    rw [heq]
    refine ((((hasDerivAt_id' (x 3)).const_mul (2 * f (x 0))).neg).add
      (hasDerivAt_const (x 3) (2 * g (x 0) * x 2))).congr_deriv ?_
    dsimp [Hyy]; ring
  have hdgam := dgammaPPWave4_hasDerivAt hHuu hHux0 hHuy0
    (fun _ => by simp [Hu, update4]) (fun _ => by simp [Hx, update4]) (fun _ => by simp [Hy, update4])
    hHux2 hHxx hHxy2 hHuy3 hHxy3 hHyy
  have hl := einstein4_gPPWave4_laws H Hu Hx Hy Huu Hux Huy Hxx Hxy Hyy x
  have hharm : Hxx x + Hyy x = 0 := by simp [Hxx, Hyy]
  have hvac := hl.2.1.2 hharm
  have hR1 : riemann4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) 1 2 0 2 =
      -(f (x 0)) := by
    simp [riemann4, Fin.sum_univ_four, gammaPPWave4, dgammaPPWave4, Hxx]
  have hR2 : riemann4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) 1 2 0 3 =
      -(g (x 0)) := by
    simp [riemann4, Fin.sum_univ_four, gammaPPWave4, dgammaPPWave4, Hxy]
  exact ⟨hdg, hdgam, hvac, hl.2.2.2.2, hR1, hR2⟩

/-! ### §5.4 `4D` Oppenheimer-Snyder `k = +1` Collapsing Dust Ball & Cycloid Collapse -/

/-- `4D` closed FLRW / Oppenheimer-Snyder collapsing dust interior metric
`ds^2 = -dtau^2 + a(tau)^2 (dchi^2 + sin^2 chi (dtheta^2 + sin^2 theta dphi^2))`. -/
noncomputable def gOS4 (a : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, a (x 0) ^ 2, a (x 0) ^ 2 * Real.sin (x 1) ^ 2,
    a (x 0) ^ 2 * Real.sin (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- Exact inverse of `gOS4 a x`. -/
noncomputable def gOS4Inv (a : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, (a (x 0) ^ 2)⁻¹, (a (x 0) ^ 2 * Real.sin (x 1) ^ 2)⁻¹,
    (a (x 0) ^ 2 * Real.sin (x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹]

/-- Coordinate partial derivatives `d_mu (gOS4 a)_{alpha beta}`. -/
noncomputable def dgOS4 (a ap : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 =>
    let av := a (x 0); let apv := ap (x 0)
    let sch := Real.sin (x 1); let sth := Real.sin (x 2)
    Matrix.diagonal ![0, 2 * av * apv, 2 * av * apv * sch ^ 2, 2 * av * apv * sch ^ 2 * sth ^ 2]
  | 1 =>
    let av := a (x 0); let sch := Real.sin (x 1); let cch := Real.cos (x 1); let sth := Real.sin (x 2)
    Matrix.diagonal ![0, 0, 2 * av ^ 2 * sch * cch, 2 * av ^ 2 * sch * cch * sth ^ 2]
  | 2 =>
    let av := a (x 0); let sch := Real.sin (x 1); let sth := Real.sin (x 2); let cth := Real.cos (x 2)
    Matrix.diagonal ![0, 0, 0, 2 * av ^ 2 * sch ^ 2 * sth * cth]
  | 3 => 0

/-- Closed-form Christoffel symbols `gammaOS4` of the `4D` `k = +1` Oppenheimer-Snyder dust metric. -/
noncomputable def gammaOS4 (a ap : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 =>
    let av := a (x 0); let apv := ap (x 0)
    let sch := Real.sin (x 1); let sth := Real.sin (x 2)
    Matrix.diagonal ![0, av * apv, av * apv * sch ^ 2, av * apv * sch ^ 2 * sth ^ 2]
  | 1 =>
    let av := a (x 0); let apv := ap (x 0)
    let sch := Real.sin (x 1); let cch := Real.cos (x 1); let sth := Real.sin (x 2)
    !![0, apv / av, 0, 0;
       apv / av, 0, 0, 0;
       0, 0, -(sch * cch), 0;
       0, 0, 0, -(sch * cch * sth ^ 2)]
  | 2 =>
    let av := a (x 0); let apv := ap (x 0)
    let sch := Real.sin (x 1); let cch := Real.cos (x 1)
    let sth := Real.sin (x 2); let cth := Real.cos (x 2)
    !![0, 0, apv / av, 0;
       0, 0, cch / sch, 0;
       apv / av, cch / sch, 0, 0;
       0, 0, 0, -(sth * cth)]
  | 3 =>
    let av := a (x 0); let apv := ap (x 0)
    let sch := Real.sin (x 1); let cch := Real.cos (x 1)
    let sth := Real.sin (x 2); let cth := Real.cos (x 2)
    !![0, 0, 0, apv / av;
       0, 0, 0, cch / sch;
       0, 0, 0, cth / sth;
       apv / av, cch / sch, cth / sth, 0]

/-- Coordinate partial derivatives `d_alpha (gammaOS4 a ap)^lam_{mu nu}`. -/
noncomputable def dgammaOS4 (a ap app : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 =>
    let d := ap (x 0) ^ 2 + a (x 0) * app (x 0)
    let sch := Real.sin (x 1); let sth := Real.sin (x 2)
    Matrix.diagonal ![0, d, d * sch ^ 2, d * sch ^ 2 * sth ^ 2]
  | 0, 1 =>
    let q := (app (x 0) * a (x 0) - ap (x 0) ^ 2) / a (x 0) ^ 2
    !![0, q, 0, 0; q, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 0, 2 =>
    let q := (app (x 0) * a (x 0) - ap (x 0) ^ 2) / a (x 0) ^ 2
    !![0, 0, q, 0; 0, 0, 0, 0; q, 0, 0, 0; 0, 0, 0, 0]
  | 0, 3 =>
    let q := (app (x 0) * a (x 0) - ap (x 0) ^ 2) / a (x 0) ^ 2
    !![0, 0, 0, q; 0, 0, 0, 0; 0, 0, 0, 0; q, 0, 0, 0]
  | 1, 0 =>
    let aap := a (x 0) * ap (x 0)
    let sch := Real.sin (x 1); let cch := Real.cos (x 1); let sth := Real.sin (x 2)
    Matrix.diagonal ![0, 0, 2 * aap * sch * cch, 2 * aap * sch * cch * sth ^ 2]
  | 1, 1 =>
    let sch := Real.sin (x 1); let cch := Real.cos (x 1); let sth := Real.sin (x 2)
    Matrix.diagonal ![0, 0, sch ^ 2 - cch ^ 2, (sch ^ 2 - cch ^ 2) * sth ^ 2]
  | 1, 2 =>
    let sch := Real.sin (x 1)
    !![0, 0, 0, 0; 0, 0, -(1 / sch ^ 2), 0; 0, -(1 / sch ^ 2), 0, 0; 0, 0, 0, 0]
  | 1, 3 =>
    let sch := Real.sin (x 1)
    !![0, 0, 0, 0; 0, 0, 0, -(1 / sch ^ 2); 0, 0, 0, 0; 0, -(1 / sch ^ 2), 0, 0]
  | 2, 0 =>
    let aap := a (x 0) * ap (x 0)
    let sch := Real.sin (x 1); let sth := Real.sin (x 2); let cth := Real.cos (x 2)
    Matrix.diagonal ![0, 0, 0, 2 * aap * sch ^ 2 * sth * cth]
  | 2, 1 =>
    let sch := Real.sin (x 1); let cch := Real.cos (x 1); let sth := Real.sin (x 2); let cth := Real.cos (x 2)
    Matrix.diagonal ![0, 0, 0, -(2 * sch * cch * sth * cth)]
  | 2, 2 =>
    let sth := Real.sin (x 2); let cth := Real.cos (x 2)
    Matrix.diagonal ![0, 0, 0, sth ^ 2 - cth ^ 2]
  | 2, 3 =>
    let sth := Real.sin (x 2)
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(1 / sth ^ 2); 0, 0, -(1 / sth ^ 2), 0]
  | _, _ => 0

/-- Parametric cycloid dust scale factor `a(eta) = (a_0 / 2) (1 + cos eta)`. -/
noncomputable def a_cycloid_OS (a0 eta : ℝ) : ℝ := (a0 / 2) * (1 + Real.cos eta)

/-- Parametric cycloid proper time `tau(eta) = (a_0 / 2) (eta + sin eta)` (`R_s = a_0`). -/
noncomputable def tau_cycloid_OS (a0 eta : ℝ) : ℝ := (a0 / 2) * (eta + Real.sin eta)

private lemma gOS4_mul_inv {a : ℝ → ℝ} {x : Fin 4 → ℝ}
    (ha : a (x 0) ≠ 0) (hs1 : Real.sin (x 1) ≠ 0) (hs2 : Real.sin (x 2) ≠ 0) :
    gOS4 a x * gOS4Inv a x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gOS4, gOS4Inv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    (try field_simp [ha, hs1, hs2])

private lemma koszul4_gOS4_eq {a ap : ℝ → ℝ} {x : Fin 4 → ℝ}
    (ha : a (x 0) ≠ 0) (hs1 : Real.sin (x 1) ≠ 0) (hs2 : Real.sin (x 2) ≠ 0)
    (lam mu nu : Fin 4) :
    koszul4 (gOS4Inv a x) (dgOS4 a ap x) lam mu nu = gammaOS4 a ap x lam mu nu := by
  fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp [koszul4, Fin.sum_univ_four, gOS4Inv, dgOS4, gammaOS4] <;>
    field_simp [ha, hs1, hs2]

private lemma dgOS4_hasDerivAt {a ap : ℝ → ℝ} {x : Fin 4 → ℝ}
    (ha_der : HasDerivAt a (ap (x 0)) (x 0)) (mu a' b' : Fin 4) :
    HasDerivAt (fun s => gOS4 a (update4 x mu s) a' b') (dgOS4 a ap x mu a' b') (x mu) := by
  have h_tau11 : HasDerivAt (fun s => a s ^ 2) (2 * a (x 0) * ap (x 0)) (x 0) := by
    refine (ha_der.fun_pow 2).congr_deriv ?_; ring
  have h_tau22 : HasDerivAt (fun s => a s ^ 2 * Real.sin (x 1) ^ 2)
      (2 * a (x 0) * ap (x 0) * Real.sin (x 1) ^ 2) (x 0) := by
    refine ((ha_der.fun_pow 2).mul_const (Real.sin (x 1) ^ 2)).congr_deriv ?_; ring
  have h_tau33 : HasDerivAt (fun s => a s ^ 2 * Real.sin (x 1) ^ 2 * Real.sin (x 2) ^ 2)
      (2 * a (x 0) * ap (x 0) * Real.sin (x 1) ^ 2 * Real.sin (x 2) ^ 2) (x 0) := by
    refine (((ha_der.fun_pow 2).mul_const (Real.sin (x 1) ^ 2)).mul_const
      (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
  have hs1 : HasDerivAt (fun χ => Real.sin χ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    refine ((Real.hasDerivAt_sin (x 1)).fun_pow 2).congr_deriv ?_; ring
  have h_chi22 : HasDerivAt (fun χ => a (x 0) ^ 2 * Real.sin χ ^ 2)
      (2 * a (x 0) ^ 2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    refine (hs1.const_mul (a (x 0) ^ 2)).congr_deriv ?_; ring
  have h_chi33 : HasDerivAt (fun χ => a (x 0) ^ 2 * Real.sin χ ^ 2 * Real.sin (x 2) ^ 2)
      (2 * a (x 0) ^ 2 * Real.sin (x 1) * Real.cos (x 1) * Real.sin (x 2) ^ 2) (x 1) := by
    refine ((hs1.const_mul (a (x 0) ^ 2)).mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
  have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_; ring
  have h_th33 : HasDerivAt (fun θ => a (x 0) ^ 2 * Real.sin (x 1) ^ 2 * Real.sin θ ^ 2)
      (2 * a (x 0) ^ 2 * Real.sin (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    refine (hs2.const_mul (a (x 0) ^ 2 * Real.sin (x 1) ^ 2)).congr_deriv ?_; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    fin_cases a' <;> fin_cases b' <;>
    simp [gOS4, dgOS4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | exact h_tau11
      | exact h_tau22
      | exact h_tau33
      | exact h_chi22
      | exact h_chi33
      | exact h_th33

private lemma dgammaOS4_hasDerivAt_q0 {a ap app : ℝ → ℝ} {x : Fin 4 → ℝ}
    (ha : a (x 0) ≠ 0) (ha_der : HasDerivAt a (ap (x 0)) (x 0))
    (hap_der : HasDerivAt ap (app (x 0)) (x 0)) (lam a' b' : Fin 4) :
    HasDerivAt (fun s => gammaOS4 a ap (update4 x 0 s) lam a' b')
      (dgammaOS4 a ap app x 0 lam a' b') (x 0) := by
  have hd_aap : HasDerivAt (fun τ => a τ * ap τ) (ap (x 0) ^ 2 + a (x 0) * app (x 0)) (x 0) := by
    refine (ha_der.mul hap_der).congr_deriv ?_; ring
  have hd_aap2 : HasDerivAt (fun τ => a τ * ap τ * Real.sin (x 1) ^ 2)
      ((ap (x 0) ^ 2 + a (x 0) * app (x 0)) * Real.sin (x 1) ^ 2) (x 0) := by
    refine (hd_aap.mul_const (Real.sin (x 1) ^ 2)).congr_deriv ?_; ring
  have hd_aap3 : HasDerivAt (fun τ => a τ * ap τ * Real.sin (x 1) ^ 2 * Real.sin (x 2) ^ 2)
      ((ap (x 0) ^ 2 + a (x 0) * app (x 0)) * Real.sin (x 1) ^ 2 * Real.sin (x 2) ^ 2) (x 0) := by
    refine ((hd_aap.mul_const (Real.sin (x 1) ^ 2)).mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
  have hd_quot : HasDerivAt (fun τ => ap τ / a τ)
      ((app (x 0) * a (x 0) - ap (x 0) ^ 2) / a (x 0) ^ 2) (x 0) := by
    refine (hap_der.fun_div ha_der ha).congr_deriv ?_; ring
  fin_cases lam <;> fin_cases a' <;> fin_cases b' <;>
    simp [gammaOS4, dgammaOS4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | exact hd_aap
      | exact hd_aap2
      | exact hd_aap3
      | exact hd_quot

private lemma dgammaOS4_hasDerivAt_q1 {a ap app : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hs1 : Real.sin (x 1) ≠ 0) (lam a' b' : Fin 4) :
    HasDerivAt (fun s => gammaOS4 a ap (update4 x 1 s) lam a' b')
      (dgammaOS4 a ap app x 1 lam a' b') (x 1) := by
  have hs1_2 : HasDerivAt (fun χ => Real.sin χ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    refine ((Real.hasDerivAt_sin (x 1)).fun_pow 2).congr_deriv ?_; ring
  have hc_022 : HasDerivAt (fun χ => a (x 0) * ap (x 0) * Real.sin χ ^ 2)
      (2 * a (x 0) * ap (x 0) * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    refine (hs1_2.const_mul (a (x 0) * ap (x 0))).congr_deriv ?_; ring
  have hc_033 : HasDerivAt (fun χ => a (x 0) * ap (x 0) * Real.sin χ ^ 2 * Real.sin (x 2) ^ 2)
      (2 * a (x 0) * ap (x 0) * Real.sin (x 1) * Real.cos (x 1) * Real.sin (x 2) ^ 2) (x 1) := by
    refine ((hs1_2.const_mul (a (x 0) * ap (x 0))).mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
  have hsc1 : HasDerivAt (fun χ => -(Real.sin χ * Real.cos χ))
      (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) (x 1) := by
    refine ((Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1))).neg.congr_deriv ?_; ring
  have hsc1_33 : HasDerivAt (fun χ => -(Real.sin χ * Real.cos χ * Real.sin (x 2) ^ 2))
      ((Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) * Real.sin (x 2) ^ 2) (x 1) := by
    have heq : (fun χ => -(Real.sin χ * Real.cos χ * Real.sin (x 2) ^ 2)) =
        fun χ => -(Real.sin χ * Real.cos χ) * Real.sin (x 2) ^ 2 := by ext χ; ring
    rw [heq]
    refine (hsc1.mul_const (Real.sin (x 2) ^ 2)).congr_deriv ?_; ring
  have hcot1 : HasDerivAt (fun χ => Real.cos χ / Real.sin χ) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    have hd := (Real.hasDerivAt_cos (x 1)).fun_div (Real.hasDerivAt_sin (x 1)) hs1
    refine hd.congr_deriv ?_; have h := Real.sin_sq_add_cos_sq (x 1); field_simp [hs1]; linarith
  fin_cases lam <;> fin_cases a' <;> fin_cases b' <;>
    simp [gammaOS4, dgammaOS4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | (refine hc_022.congr_deriv ?_; ring)
      | (refine hc_033.congr_deriv ?_; ring)
      | (refine hsc1.congr_deriv ?_; ring)
      | (refine hsc1_33.congr_deriv ?_; ring)
      | (refine hcot1.congr_deriv ?_; ring)

private lemma dgammaOS4_hasDerivAt_q2 {a ap app : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hs2 : Real.sin (x 2) ≠ 0) (lam a' b' : Fin 4) :
    HasDerivAt (fun s => gammaOS4 a ap (update4 x 2 s) lam a' b')
      (dgammaOS4 a ap app x 2 lam a' b') (x 2) := by
  have hs2_2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    refine ((Real.hasDerivAt_sin (x 2)).fun_pow 2).congr_deriv ?_; ring
  have ht_033 : HasDerivAt (fun θ => a (x 0) * ap (x 0) * Real.sin (x 1) ^ 2 * Real.sin θ ^ 2)
      (2 * a (x 0) * ap (x 0) * Real.sin (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    refine (hs2_2.const_mul (a (x 0) * ap (x 0) * Real.sin (x 1) ^ 2)).congr_deriv ?_; ring
  have ht_133 : HasDerivAt (fun θ => -(Real.sin (x 1) * Real.cos (x 1) * Real.sin θ ^ 2))
      (-(2 * Real.sin (x 1) * Real.cos (x 1) * Real.sin (x 2) * Real.cos (x 2))) (x 2) := by
    have heq : (fun θ => -(Real.sin (x 1) * Real.cos (x 1) * Real.sin θ ^ 2)) =
        fun θ => -(Real.sin (x 1) * Real.cos (x 1)) * Real.sin θ ^ 2 := by ext θ; ring
    rw [heq]
    refine (hs2_2.const_mul (-(Real.sin (x 1) * Real.cos (x 1)))).congr_deriv ?_; ring
  have hsc2 : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    refine ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg.congr_deriv ?_; ring
  have hcot2 : HasDerivAt (fun θ => Real.cos θ / Real.sin θ) (-(1 / Real.sin (x 2) ^ 2)) (x 2) := by
    have hd := (Real.hasDerivAt_cos (x 2)).fun_div (Real.hasDerivAt_sin (x 2)) hs2
    refine hd.congr_deriv ?_; have h := Real.sin_sq_add_cos_sq (x 2); field_simp [hs2]; linarith
  fin_cases lam <;> fin_cases a' <;> fin_cases b' <;>
    simp [gammaOS4, dgammaOS4, update4] <;>
    first
      | exact hasDerivAt_const _ _
      | (refine ht_033.congr_deriv ?_; ring)
      | (refine ht_133.congr_deriv ?_; ring)
      | (refine hsc2.congr_deriv ?_; ring)
      | (refine hcot2.congr_deriv ?_; ring)

private lemma dgammaOS4_hasDerivAt {a ap app : ℝ → ℝ} {x : Fin 4 → ℝ}
    (ha : a (x 0) ≠ 0) (hs1 : Real.sin (x 1) ≠ 0) (hs2 : Real.sin (x 2) ≠ 0)
    (ha_der : HasDerivAt a (ap (x 0)) (x 0)) (hap_der : HasDerivAt ap (app (x 0)) (x 0))
    (q lam a' b' : Fin 4) :
    HasDerivAt (fun s => gammaOS4 a ap (update4 x q s) lam a' b')
      (dgammaOS4 a ap app x q lam a' b') (x q) := by
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · exact dgammaOS4_hasDerivAt_q0 ha ha_der hap_der lam a' b'
  · exact dgammaOS4_hasDerivAt_q1 hs1 lam a' b'
  · exact dgammaOS4_hasDerivAt_q2 hs2 lam a' b'
  · fin_cases lam <;> fin_cases a' <;> fin_cases b' <;>
      simp [gammaOS4, dgammaOS4, update4] <;>
      exact hasDerivAt_const _ _

set_option maxHeartbeats 800000 in
private lemma einstein4_gOS4_laws {a ap app : ℝ → ℝ} {x : Fin 4 → ℝ}
    (ha : a (x 0) ≠ 0) (hs1 : Real.sin (x 1) ≠ 0) (hs2 : Real.sin (x 2) ≠ 0) :
    (einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) 0 0 =
      3 * (ap (x 0) ^ 2 + 1) / a (x 0) ^ 2) ∧
    (∀ i : Fin 3,
      einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) i.succ i.succ =
        -(gOS4 a x i.succ i.succ * (2 * a (x 0) * app (x 0) + ap (x 0) ^ 2 + 1) / a (x 0) ^ 2)) ∧
    (∀ mu nu : Fin 4, mu ≠ nu →
      einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) mu nu = 0) ∧
    (ricciScalar4 (gOS4Inv a x) (ricci4 (gammaOS4 a ap x) (dgammaOS4 a ap app x)) =
      6 * (a (x 0) * app (x 0) + ap (x 0) ^ 2 + 1) / a (x 0) ^ 2) ∧
    (∀ R_s : ℝ,
      ap (x 0) ^ 2 + 1 = R_s / a (x 0) →
      2 * a (x 0) * app (x 0) + ap (x 0) ^ 2 + 1 = 0 →
      einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) 0 0 =
        3 * R_s / a (x 0) ^ 3 ∧
      (∀ mu nu : Fin 4, (mu ≠ 0 ∨ nu ≠ 0) →
        einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) mu nu = 0) ∧
      (∀ dE0 : ℝ, ∀ nu : Fin 4,
        divCov2Down4 (gOS4Inv a x) (gammaOS4 a ap x)
          (einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x))
          (fun p m n => if p = 0 ∧ m = 0 ∧ n = 0 then dE0 else 0) nu =
          if nu = 0 then -(dE0 + 3 * (ap (x 0) / a (x 0)) * (3 * R_s / a (x 0) ^ 3)) else 0)) := by
  have hsc1 : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  have hsc2 : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hRic : ∀ mu nu : Fin 4,
      ricci4 (gammaOS4 a ap x) (dgammaOS4 a ap app x) mu nu =
        if mu = nu then
          ![-(3 * app (x 0) / a (x 0)),
            gOS4 a x 1 1 * (a (x 0) * app (x 0) + 2 * ap (x 0) ^ 2 + 2) / a (x 0) ^ 2,
            gOS4 a x 2 2 * (a (x 0) * app (x 0) + 2 * ap (x 0) ^ 2 + 2) / a (x 0) ^ 2,
            gOS4 a x 3 3 * (a (x 0) * app (x 0) + 2 * ap (x 0) ^ 2 + 2) / a (x 0) ^ 2] mu
        else 0 := by
    intro mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp only [ricci4, Fin.sum_univ_four, gammaOS4, dgammaOS4, gOS4, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.zero_apply] <;>
      simp <;>
      (try field_simp [ha, hs1, hs2]) <;> (try rw [hsc1]) <;> (try rw [hsc2]) <;> (try ring)
  have hRsc : ricciScalar4 (gOS4Inv a x) (ricci4 (gammaOS4 a ap x) (dgammaOS4 a ap app x)) =
      6 * (a (x 0) * app (x 0) + ap (x 0) ^ 2 + 1) / a (x 0) ^ 2 := by
    simp [ricciScalar4, Fin.sum_univ_four, gOS4Inv, hRic, gOS4]
    first | (field_simp [ha, hs1, hs2]; done) | (field_simp [ha, hs1, hs2]; ring)
  have h00 : einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) 0 0 =
      3 * (ap (x 0) ^ 2 + 1) / a (x 0) ^ 2 := by
    simp [einstein4, gOS4, hRic, hRsc]
    first | (field_simp [ha]; done) | (field_simp [ha]; ring)
  have hii : ∀ i : Fin 3,
      einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) i.succ i.succ =
        -(gOS4 a x i.succ i.succ * (2 * a (x 0) * app (x 0) + ap (x 0) ^ 2 + 1) / a (x 0) ^ 2) := by
    intro i
    fin_cases i <;>
      (simp [einstein4, gOS4, hRic, hRsc]; first | (field_simp [ha]; done) | (field_simp [ha]; ring))
  have hoff : ∀ mu nu : Fin 4, mu ≠ nu →
      einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) mu nu = 0 := by
    intro mu nu hne
    fin_cases mu <;> fin_cases nu <;>
      simp_all [einstein4, gOS4]
  refine ⟨h00, hii, hoff, hRsc, fun R_s hFr1 hFr2 => ?_⟩
  have hd00 : einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) 0 0 =
      3 * R_s / a (x 0) ^ 3 := by
    rw [h00, hFr1]; field_simp [ha]
  have hd_other : ∀ mu nu : Fin 4, (mu ≠ 0 ∨ nu ≠ 0) →
      einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) mu nu = 0 := by
    intro mu nu hor
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ (not_and_or.2 hor)
    · exact hoff 0 1 (by decide)
    · exact hoff 0 2 (by decide)
    · exact hoff 0 3 (by decide)
    · exact hoff 1 0 (by decide)
    · simpa [hFr2] using hii 0
    · exact hoff 1 2 (by decide)
    · exact hoff 1 3 (by decide)
    · exact hoff 2 0 (by decide)
    · exact hoff 2 1 (by decide)
    · simpa [hFr2] using hii 1
    · exact hoff 2 3 (by decide)
    · exact hoff 3 0 (by decide)
    · exact hoff 3 1 (by decide)
    · exact hoff 3 2 (by decide)
    · simpa [hFr2] using hii 2
  refine ⟨hd00, hd_other, fun dE0 nu => ?_⟩
  have hE_mat : einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) =
      fun m n => if m = 0 ∧ n = 0 then 3 * R_s / a (x 0) ^ 3 else 0 := by
    ext m n
    split_ifs with hm
    · rcases hm with ⟨rfl, rfl⟩; exact hd00
    · exact hd_other m n (not_and_or.1 hm)
  rcases fin4_cases nu with rfl | rfl | rfl | rfl
  · simp only [divCov2Down4, covDeriv2Down4, Fin.sum_univ_four, hE_mat]
    simp [gOS4Inv, gammaOS4]
    field_simp [ha, hs1, hs2]; ring
  · simp only [divCov2Down4, covDeriv2Down4, Fin.sum_univ_four, hE_mat]
    simp [gOS4Inv, gammaOS4]
  · simp only [divCov2Down4, covDeriv2Down4, Fin.sum_univ_four, hE_mat]
    simp [gOS4Inv, gammaOS4]
  · simp only [divCov2Down4, covDeriv2Down4, Fin.sum_univ_four, hE_mat]
    simp [gOS4Inv, gammaOS4]

private lemma cycloid_OS_collapse_laws {a0 : ℝ} (ha0 : 0 < a0) :
    a_cycloid_OS a0 0 = a0 ∧
    a_cycloid_OS a0 Real.pi = 0 ∧
    tau_cycloid_OS a0 0 = 0 ∧
    tau_cycloid_OS a0 Real.pi = (Real.pi / 2) * a0 ∧
    (∀ eta : ℝ,
      HasDerivAt (a_cycloid_OS a0) (-(a0 / 2) * Real.sin eta) eta ∧
      HasDerivAt (tau_cycloid_OS a0) ((a0 / 2) * (1 + Real.cos eta)) eta ∧
      (0 < eta → eta < Real.pi →
        0 < a_cycloid_OS a0 eta ∧
        let ap_val := (-(a0 / 2) * Real.sin eta) / ((a0 / 2) * (1 + Real.cos eta))
        let app_val := (-2 : ℝ) / (a0 * (1 + Real.cos eta) ^ 2)
        ap_val ^ 2 + 1 = a0 / a_cycloid_OS a0 eta ∧
        2 * a_cycloid_OS a0 eta * app_val + ap_val ^ 2 + 1 = 0)) := by
  refine ⟨by simp [a_cycloid_OS]; ring, by simp [a_cycloid_OS], by simp [tau_cycloid_OS],
    by simp [tau_cycloid_OS]; ring, fun eta => ⟨?_, ?_, fun h0 hpi => ?_⟩⟩
  · refine (((hasDerivAt_const eta (1 : ℝ)).add (Real.hasDerivAt_cos eta)).const_mul
      (a0 / 2)).congr_deriv ?_; ring
  · exact ((hasDerivAt_id' eta).add (Real.hasDerivAt_sin eta)).const_mul (a0 / 2)
  · have hcos_lt : -1 < Real.cos eta := by
      have hc : Real.cos Real.pi < Real.cos eta :=
        Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
      simpa using hc
    have h1cos : 0 < 1 + Real.cos eta := by linarith
    have hapos : 0 < a_cycloid_OS a0 eta := by unfold a_cycloid_OS; positivity
    have hsc : Real.sin eta ^ 2 = (1 - Real.cos eta) * (1 + Real.cos eta) := by
      linarith [Real.sin_sq_add_cos_sq eta]
    refine ⟨hapos, ?_, ?_⟩
    · dsimp only [a_cycloid_OS]
      calc ((-(a0 / 2) * Real.sin eta) / ((a0 / 2) * (1 + Real.cos eta))) ^ 2 + 1
          = Real.sin eta ^ 2 / (1 + Real.cos eta) ^ 2 + 1 := by
              field_simp [ha0.ne', h1cos.ne']
        _ = (1 - Real.cos eta) / (1 + Real.cos eta) + 1 := by
            rw [hsc]; field_simp [h1cos.ne']
        _ = a0 / ((a0 / 2) * (1 + Real.cos eta)) := by
            field_simp [ha0.ne', h1cos.ne']; ring
    · dsimp only [a_cycloid_OS]
      have h1 : ((-(a0 / 2) * Real.sin eta) / ((a0 / 2) * (1 + Real.cos eta))) ^ 2 + 1 =
          2 / (1 + Real.cos eta) := by
        rw [show ((-(a0 / 2) * Real.sin eta) / ((a0 / 2) * (1 + Real.cos eta))) ^ 2 + 1 =
            Real.sin eta ^ 2 / (1 + Real.cos eta) ^ 2 + 1 by
              field_simp [ha0.ne', h1cos.ne'],
          hsc]
        field_simp [h1cos.ne']; ring
      rw [add_assoc, h1]
      field_simp [ha0.ne', h1cos.ne']; ring

/-! ## §6. Dynamical `4D` Einstein Headline Theorem (`CRY-143`) & Bundled Master Theorem -/

/-- **Headline Theorem 2 (`EinsteinInTime_4DContractedBianchi_KasnerVacuum_VaidyaRadiating_And_NonlinearPPWave_CRY143`, `CRY-143` / `EIN-063`, `shape, not a result`):**
1. **Exact `4D` Contracted Bianchi Identity (`divCov2Down4 = 0`):**
   - For ANY `C^3` `4D` metric `(g, gInv)` with symmetric coordinate partials up to order `3`, proves
     exact `HasDerivAt` of `einstein4` and vanishing covariant divergence `nabla^mu G_{mu nu} = 0`
     (`4` components).
   - Instantiates `HasDerivAt` and `divCov2Down4 = 0` directly on arbitrary `C^3` time-dependent
     spherical metrics `gSphTD4(t, r)` (`e^{2 alpha(t,r)}`, `e^{2 beta(t,r)}`).
2. **Exact `3+1` ADM Hamiltonian & Momentum Constraints:**
   - For general `(N, gamma_ij)` zero-shift `3+1` slices (arbitrary symmetric invertible `3 x 3`
     spatial metric `gam3`), proves exact Gauss-Codazzi Hamiltonian constraint
     `2 n^mu n^nu G_{mu nu} = {}^{(3)}R + K^2 - K_{ij} K^{ij}` and Momentum constraint
     `-n^mu G_{mu i} = D_j (K^j_i - delta^j_i K)`.
   - Instantiates both constraints on dynamical `gSphTD4(t, r)` AND on nonzero-shift
     Painleve-Gullstrand `gPG4` (`n^mu = (1, -v, 0, 0)`, `{}^{(3)}R = 0`, `K^2 - K_{ij} K^{ij} = 0`,
     `admMomDiv = 0`).
3. **Exact Nonlinear Dynamical `4D` Vacuum & Radiating Solutions (with `HasDerivAt` in time and space):**
   - **`4D` Anisotropic Kasner Vacuum:** `HasDerivAt` of metric and Christoffels, `G_{00} = (S_1^2 - S_2) / (2 t^2)`,
     full `16`-component `einstein4 = 0` and `divCov2Down4 = 0` under `S_1 = 1, S_2 = 1`, exact
     derived `kretschmann4 = -16 p_0 p_1 p_2 / t^4`, and curved non-flat witnesses `(-1/3, 2/3, 2/3)`
     (`K = 64 / (27 t^4) -> +infty`) and `(-2/7, 3/7, 6/7)` (`K = 576 / (343 t^4) -> +infty`).
   - **`4D` Vaidya Radiating Null-Dust Metric:** `HasDerivAt` wrt `(v, r, theta, phi)`, full `16`-component
     `einstein4 = 8 pi G T^{null}`, `ricciScalar4 = 0`, null radiation covector `gInv l l = 0`, and
     exact `divCov2Down4 = 0` (`4` components).
   - **`4D` Nonlinear Exact `pp`-Wave:** `HasDerivAt` of metric and Christoffels wrt `(u, v, x, y)`,
     `G_{00} = -(1/2)(H_{xx} + H_{yy})`, other `15` components `= 0`, `einstein4 = 0 <-> H_{xx} + H_{yy} = 0`,
     `ricciScalar4 = 0`, structural `divCov2Down4 = 0` against any quantified `dE` with `dE p mu nu = 0`
     for `mu != 0` or `nu != 0` and `dE 1 mu nu = 0` (without proving `HasDerivAt` of `einstein4` wrt
     coordinates, unlike `gSphTD4` and Vaidya), `kretschmann4 = 0`, and curved harmonic wave witness `H_ppQuad f g`.
   - **`4D` Oppenheimer-Snyder `k = +1` Collapsing Dust Ball:** `HasDerivAt` of metric and Christoffels wrt
     `(tau, chi, theta, phi)`, `G_{00} = 3 (a'^2 + 1) / a^2 = 3 R_s / a^3`, `G_{ii} = 0` (`P = 0`),
     structural Bianchi consistency reducing `divCov2Down4` to `-(dE0 + 3 (a'/a) (3 R_s / a^3))`
     for a quantified `dE0` (without proving `HasDerivAt` of `einstein4` wrt coordinates, unlike
     `gSphTD4` and Vaidya), and exact cycloid collapse `a_cycloid_OS a_0 pi = 0` at finite `tau = (pi / 2) a_0`. -/
theorem EinsteinInTime_4DContractedBianchi_KasnerVacuum_VaidyaRadiating_And_NonlinearPPWave_CRY143 :
    (∀ {g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
        {dg_fn : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
        {d2g_fn : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
        {d3g_x : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
        {x : Fin 4 → ℝ},
      (∀ (y : Fin 4 → ℝ) (a b : Fin 4), g y a b = g y b a) →
      (∀ (y : Fin 4 → ℝ) (a b : Fin 4), gInv y a b = gInv y b a) →
      (∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), g (update4 x p s) * gInv (update4 x p s) = 1) →
      (∀ (y : Fin 4 → ℝ) (q a b : Fin 4), dg_fn y q a b = dg_fn y q b a) →
      (∀ (y : Fin 4 → ℝ) (q r a b : Fin 4), d2g_fn y q r a b = d2g_fn y q r b a) →
      (∀ q r a b : Fin 4, d2g_fn x q r a b = d2g_fn x r q a b) →
      (∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x p q r b a) →
      (∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x q p r a b) →
      (∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x p r q a b) →
      (∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ a b : Fin 4,
        HasDerivAt (fun u => g (update4 x p u) a b) (dg_fn (update4 x p s) p a b) s) →
      (∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ q a b : Fin 4,
        HasDerivAt (fun u => dg_fn (update4 x p u) q a b) (d2g_fn (update4 x p s) p q a b) s) →
      (∀ p q r a b : Fin 4,
        HasDerivAt (fun u => d2g_fn (update4 x p u) q r a b) (d3g_x p q r a b) (x p)) →
      (∀ p mu nu : Fin 4,
        HasDerivAt (fun s =>
          let y := update4 x p s
          einstein4 (g y) (gInv y) (koszul4 (gInv y) (dg_fn y))
            (dkoszul4 (gInv y) (dg_fn y) (d2g_fn y)) mu nu)
          (deinstein4 (g x) (gInv x) (dg_fn x) (dgInvOfDg (gInv x) (dg_fn x))
            (koszul4 (gInv x) (dg_fn x))
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x))
            (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x) p mu nu) (x p)) ∧
      (∀ nu : Fin 4,
        divCov2Down4 (gInv x) (koszul4 (gInv x) (dg_fn x))
          (einstein4 (g x) (gInv x) (koszul4 (gInv x) (dg_fn x))
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x)))
          (deinstein4 (g x) (gInv x) (dg_fn x) (dgInvOfDg (gInv x) (dg_fn x))
            (koszul4 (gInv x) (dg_fn x))
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x))
            (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x)) nu = 0)) ∧
    (∀ (r0 : ℝ) (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr
        α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ),
      0 ≤ r0 → r0 < x 1 → Real.sin (x 2) ≠ 0 →
      (∀ t r : ℝ, r0 < r →
        HasDerivAt (fun s => α s r) (α_t t r) t ∧ HasDerivAt (fun s => β s r) (β_t t r) t) →
      (∀ t r : ℝ, r0 < r →
        HasDerivAt (fun ρ => α t ρ) (α_r t r) r ∧ HasDerivAt (fun ρ => β t ρ) (β_r t r) r) →
      (∀ t r : ℝ, r0 < r →
        HasDerivAt (fun s => α_t s r) (α_tt t r) t ∧
        HasDerivAt (fun s => α_r s r) (α_tr t r) t ∧
        HasDerivAt (fun s => β_t s r) (β_tt t r) t ∧
        HasDerivAt (fun s => β_r s r) (β_tr t r) t) →
      (∀ t r : ℝ, r0 < r →
        HasDerivAt (fun ρ => α_t t ρ) (α_tr t r) r ∧
        HasDerivAt (fun ρ => α_r t ρ) (α_rr t r) r ∧
        HasDerivAt (fun ρ => β_t t ρ) (β_tr t r) r ∧
        HasDerivAt (fun ρ => β_r t ρ) (β_rr t r) r) →
      (∀ t r : ℝ, r0 < r →
        HasDerivAt (fun s => α_tt s r) (α_ttt t r) t ∧
        HasDerivAt (fun s => α_tr s r) (α_ttr t r) t ∧
        HasDerivAt (fun s => α_rr s r) (α_trr t r) t ∧
        HasDerivAt (fun s => β_tt s r) (β_ttt t r) t ∧
        HasDerivAt (fun s => β_tr s r) (β_ttr t r) t ∧
        HasDerivAt (fun s => β_rr s r) (β_trr t r) t) →
      (∀ t r : ℝ, r0 < r →
        HasDerivAt (fun ρ => α_tt t ρ) (α_ttr t r) r ∧
        HasDerivAt (fun ρ => α_tr t ρ) (α_trr t r) r ∧
        HasDerivAt (fun ρ => α_rr t ρ) (α_rrr t r) r ∧
        HasDerivAt (fun ρ => β_tt t ρ) (β_ttr t r) r ∧
        HasDerivAt (fun ρ => β_tr t ρ) (β_trr t r) r ∧
        HasDerivAt (fun ρ => β_rr t ρ) (β_rrr t r) r) →
      let g_fn : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
        gSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1))) (y 1) (y 2)
      let gInv_fn : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
        gSphTD4Inv (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1))) (y 1) (y 2)
      let gam := gammaSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
        (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1)) (x 1) (x 2)
      let dgam := dgammaSphTD4 (Real.exp (2 * α (x 0) (x 1))) (Real.exp (2 * β (x 0) (x 1)))
        (α_t (x 0) (x 1)) (α_r (x 0) (x 1)) (β_t (x 0) (x 1)) (β_r (x 0) (x 1))
        (α_tt (x 0) (x 1)) (α_tr (x 0) (x 1)) (α_rr (x 0) (x 1))
        (β_tt (x 0) (x 1)) (β_tr (x 0) (x 1)) (β_rr (x 0) (x 1)) (x 1) (x 2)
      ∃ dE : Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∀ p mu nu : Fin 4,
          HasDerivAt (fun s =>
            let y := update4 x p s
            einstein4 (g_fn y) (gInv_fn y)
              (gammaSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
                (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1)) (y 1) (y 2))
              (dgammaSphTD4 (Real.exp (2 * α (y 0) (y 1))) (Real.exp (2 * β (y 0) (y 1)))
                (α_t (y 0) (y 1)) (α_r (y 0) (y 1)) (β_t (y 0) (y 1)) (β_r (y 0) (y 1))
                (α_tt (y 0) (y 1)) (α_tr (y 0) (y 1)) (α_rr (y 0) (y 1))
                (β_tt (y 0) (y 1)) (β_tr (y 0) (y 1)) (β_rr (y 0) (y 1)) (y 1) (y 2)) mu nu)
            (dE p mu nu) (x p)) ∧
        (∀ nu : Fin 4, divCov2Down4 (gInv_fn x) gam (einstein4 (g_fn x) (gInv_fn x) gam dgam) dE nu = 0)) ∧
    ((∀ (N Nt Ntt : ℝ) (Nx Ntx : Fin 3 → ℝ) (Nxx : Matrix (Fin 3) (Fin 3) ℝ)
        (gam3 gam3Inv dgam_t dgam_tt : Matrix (Fin 3) (Fin 3) ℝ)
        (dgam_x dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
        (dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ),
        N ≠ 0 →
        (∀ i j : Fin 3, gam3 i j = gam3 j i) →
        (∀ i j : Fin 3, gam3Inv i j = gam3Inv j i) →
        gam3 * gam3Inv = 1 →
        (∀ i j : Fin 3, dgam_t i j = dgam_t j i) →
        (∀ k i j : Fin 3, dgam_x k i j = dgam_x k j i) →
        (∀ k i j : Fin 3, dgam_tx k i j = dgam_tx k j i) →
        let g4 := gADM0 N gam3
        let g4Inv := gADM0Inv N gam3Inv
        let dg4 := dgADM0 N Nt Nx dgam_t dgam_x
        let d2g4 := d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx
        let G4 := einstein4 g4 g4Inv (koszul4 g4Inv dg4) (dkoszul4 g4Inv dg4 d2g4)
        let K := extrinsicK0 N dgam_t
        let dK_x := dExtrinsicK0_x N Nx dgam_t dgam_tx
        let dg3Inv := dgInv3OfDg gam3Inv dgam_x
        let gam3Chr := koszul3 gam3Inv dgam_x
        let dgam3Chr := dkoszul3 gam3Inv dgam_x dgam_xx
        let Rsc3 := ricciScalar3 gam3Inv (ricci3 gam3Chr dgam3Chr)
        let n := nUnitADM0 N
        g4 * g4Inv = 1 ∧
        (2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
          Rsc3 + admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K) ∧
        (∀ i : Fin 3, -∑ mu : Fin 4, n mu * G4 mu i.succ =
          admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i)) ∧
      (∀ (α β a_t ar bt br att atr arr btt btr brr r θ : ℝ), r ≠ 0 → Real.sin θ ≠ 0 →
        let e2a := Real.exp (2 * α); let e2b := Real.exp (2 * β); let N := Real.exp α
        let Nx : Fin 3 → ℝ := ![ar * N, 0, 0]
        let _gam3 := gamSph3 e2b r θ; let gam3Inv := gamSph3Inv e2b r θ
        let dgam_t : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2 * bt * e2b, 0, 0]
        let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k => match k with
          | 0 => Matrix.diagonal ![2 * br * e2b, 2 * r, 2 * r * Real.sin θ ^ 2]
          | 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * Real.sin θ * Real.cos θ]
          | 2 => 0
        let dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k => match k with
          | 0 => Matrix.diagonal ![(2 * btr + 4 * bt * br) * e2b, 0, 0] | _ => 0
        let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q => match p, q with
          | 0, 0 => Matrix.diagonal ![(2 * brr + 4 * br ^ 2) * e2b, 2, 2 * Real.sin θ ^ 2]
          | 0, 1 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
          | 1, 0 => Matrix.diagonal ![0, 0, 4 * r * Real.sin θ * Real.cos θ]
          | 1, 1 => Matrix.diagonal ![0, 0, 2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
          | _, _ => 0
        let G4 := einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
          (gammaSphTD4 e2a e2b a_t ar bt br r θ)
          (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ)
        let K := extrinsicK0 N dgam_t
        let dK_x := dExtrinsicK0_x N Nx dgam_t dgam_tx
        let dg3Inv := dgInv3OfDg gam3Inv dgam_x
        let gam3Chr := koszul3 gam3Inv dgam_x
        let dgam3Chr := dkoszul3 gam3Inv dgam_x dgam_xx
        let Rsc3 := ricciScalar3 gam3Inv (ricci3 gam3Chr dgam3Chr)
        let n := nUnitADM0 N
        2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
          Rsc3 + admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K ∧
        (∀ i : Fin 3, -∑ mu : Fin 4, n mu * G4 mu i.succ =
          admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i)) ∧
      (∀ (G M : ℝ) (x : Fin 4 → ℝ), 0 < G → 0 < M → 0 < x 1 → Real.sin (x 2) ≠ 0 →
        let R := x 1; let θ := x 2; let gam3Inv := gamSph3Inv 1 R θ
        let dgam_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k => match k with
          | 0 => Matrix.diagonal ![0, 2 * R, 2 * R * Real.sin θ ^ 2]
          | 1 => Matrix.diagonal ![0, 0, 2 * R ^ 2 * Real.sin θ * Real.cos θ] | 2 => 0
        let dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun p q => match p, q with
          | 0, 0 => Matrix.diagonal ![0, 2, 2 * Real.sin θ ^ 2]
          | 0, 1 => Matrix.diagonal ![0, 0, 4 * R * Real.sin θ * Real.cos θ]
          | 1, 0 => Matrix.diagonal ![0, 0, 4 * R * Real.sin θ * Real.cos θ]
          | 1, 1 => Matrix.diagonal ![0, 0, 2 * R ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)] | _, _ => 0
        let K := admPG_K G M R θ
        let dK_x : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k => match k with
          | 0 => Matrix.diagonal ![vppPG G M R, vPG G M R + R * vpPG G M R,
              (vPG G M R + R * vpPG G M R) * Real.sin θ ^ 2]
          | 1 => Matrix.diagonal ![0, 0, 2 * R * vPG G M R * Real.sin θ * Real.cos θ] | 2 => 0
        let dg3Inv := dgInv3OfDg gam3Inv dgam_x
        let gam3Chr := koszul3 gam3Inv dgam_x
        let dgam3Chr := dkoszul3 gam3Inv dgam_x dgam_xx
        let Rsc3 := ricciScalar3 gam3Inv (ricci3 gam3Chr dgam3Chr)
        let n := admPG_nUnit G M R
        let G4 := einstein4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x)
        (∑ mu : Fin 4, ∑ nu : Fin 4, gPG4 G M x mu nu * n mu * n nu = -1) ∧
        Rsc3 = 0 ∧
        (2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
          Rsc3 + admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K) ∧
        (∀ i : Fin 3, -∑ mu : Fin 4, n mu * G4 mu i.succ =
          admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i))) ∧
    ((∀ (p : Fin 3 → ℝ) (x : Fin 4 → ℝ), 0 < x 0 →
      (∀ mu a b : Fin 4, HasDerivAt (fun s => gKasner4 p (update4 x mu s) a b) (dgKasner4 p x mu a b) (x mu)) ∧
      (∀ q lam a b : Fin 4, HasDerivAt (fun s => gammaKasner4 p (update4 x q s) lam a b)
        (dgammaKasner4 p x q lam a b) (x q)) ∧
      gKasner4 p x * gKasner4Inv p x = 1 ∧
      (∀ lam mu nu : Fin 4, koszul4 (gKasner4Inv p x) (dgKasner4 p x) lam mu nu = gammaKasner4 p x lam mu nu) ∧
      einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) 0 0 =
        ((p 0 + p 1 + p 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) / (2 * x 0 ^ 2) ∧
      (p 0 + p 1 + p 2 = 1 → p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 →
        (∀ mu nu : Fin 4,
          einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) mu nu = 0) ∧
        ricciScalar4 (gKasner4Inv p x) (ricci4 (gammaKasner4 p x) (dgammaKasner4 p x)) = 0 ∧
        (∀ nu : Fin 4,
          divCov2Down4 (gKasner4Inv p x) (gammaKasner4 p x)
            (einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x))
            (fun _ _ _ => 0) nu = 0) ∧
        kretschmann4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) =
          -(16 * p 0 * p 1 * p 2 / x 0 ^ 4))) ∧
      (let p1 : Fin 3 → ℝ := ![-(1 / 3 : ℝ), 2 / 3, 2 / 3]
       let p2 : Fin 3 → ℝ := ![-(2 / 7 : ℝ), 3 / 7, 6 / 7]
       (p1 0 + p1 1 + p1 2 = 1 ∧ p1 0 ^ 2 + p1 1 ^ 2 + p1 2 ^ 2 = 1) ∧
       (p2 0 + p2 1 + p2 2 = 1 ∧ p2 0 ^ 2 + p2 1 ^ 2 + p2 2 ^ 2 = 1) ∧
       Tendsto (fun t : ℝ => -(16 * p1 0 * p1 1 * p1 2 / t ^ 4)) (𝓝[>] 0) atTop ∧
       Tendsto (fun t : ℝ => -(16 * p2 0 * p2 1 * p2 2 / t ^ 4)) (𝓝[>] 0) atTop)) ∧
    (∀ (G : ℝ) (M Mp Mpp : ℝ → ℝ) (x : Fin 4 → ℝ),
      x 1 ≠ 0 → Real.sin (x 2) ≠ 0 →
      HasDerivAt M (Mp (x 0)) (x 0) → HasDerivAt Mp (Mpp (x 0)) (x 0) →
      (∀ mu a b : Fin 4, HasDerivAt (fun s => gVaidya4 G M (update4 x mu s) a b)
        (dgVaidya4 G M Mp x mu a b) (x mu)) ∧
      (∀ q lam a b : Fin 4, HasDerivAt (fun s => gammaVaidya4 G M Mp (update4 x q s) lam a b)
        (dgammaVaidya4 G M Mp Mpp x q lam a b) (x q)) ∧
      gVaidya4 G M x * gVaidya4Inv G M x = 1 ∧
      (∀ lam mu nu : Fin 4,
        koszul4 (gVaidya4Inv G M x) (dgVaidya4 G M Mp x) lam mu nu = gammaVaidya4 G M Mp x lam mu nu) ∧
      (∀ mu nu : Fin 4,
        einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
            (dgammaVaidya4 G M Mp Mpp x) mu nu =
          8 * Real.pi * G * T_nullVaidya (Mp (x 0)) (x 1) mu nu) ∧
      ricciScalar4 (gVaidya4Inv G M x)
        (ricci4 (gammaVaidya4 G M Mp x) (dgammaVaidya4 G M Mp Mpp x)) = 0 ∧
      (∑ a : Fin 4, ∑ b : Fin 4, gVaidya4Inv G M x a b * lNullVaidya a * lNullVaidya b = 0) ∧
      (∀ p mu nu : Fin 4,
        HasDerivAt (fun s =>
          let y := update4 x p s
          einstein4 (gVaidya4 G M y) (gVaidya4Inv G M y) (gammaVaidya4 G M Mp y)
            (dgammaVaidya4 G M Mp Mpp y) mu nu)
          (deinsteinVaidya4 G Mp Mpp x p mu nu) (x p)) ∧
      (∀ nu : Fin 4,
        divCov2Down4 (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
          (einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
            (dgammaVaidya4 G M Mp Mpp x))
          (deinsteinVaidya4 G Mp Mpp x) nu = 0)) ∧
    ((∀ (H Hu Hx Hy Huu Hux Huy Hxx Hxy Hyy : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ),
      HasDerivAt (fun s => H (update4 x 0 s)) (Hu x) (x 0) →
      (∀ s : ℝ, H (update4 x 1 s) = H x) →
      HasDerivAt (fun s => H (update4 x 2 s)) (Hx x) (x 2) →
      HasDerivAt (fun s => H (update4 x 3 s)) (Hy x) (x 3) →
      HasDerivAt (fun s => Hu (update4 x 0 s)) (Huu x) (x 0) →
      HasDerivAt (fun s => Hx (update4 x 0 s)) (Hux x) (x 0) →
      HasDerivAt (fun s => Hy (update4 x 0 s)) (Huy x) (x 0) →
      (∀ s : ℝ, Hu (update4 x 1 s) = Hu x) →
      (∀ s : ℝ, Hx (update4 x 1 s) = Hx x) →
      (∀ s : ℝ, Hy (update4 x 1 s) = Hy x) →
      HasDerivAt (fun s => Hu (update4 x 2 s)) (Hux x) (x 2) →
      HasDerivAt (fun s => Hx (update4 x 2 s)) (Hxx x) (x 2) →
      HasDerivAt (fun s => Hy (update4 x 2 s)) (Hxy x) (x 2) →
      HasDerivAt (fun s => Hu (update4 x 3 s)) (Huy x) (x 3) →
      HasDerivAt (fun s => Hx (update4 x 3 s)) (Hxy x) (x 3) →
      HasDerivAt (fun s => Hy (update4 x 3 s)) (Hyy x) (x 3) →
      (∀ mu a b : Fin 4, HasDerivAt (fun s => gPPWave4 H (update4 x mu s) a b)
        (dgPPWave4 Hu Hx Hy x mu a b) (x mu)) ∧
      (∀ q lam a b : Fin 4, HasDerivAt (fun s => gammaPPWave4 Hu Hx Hy (update4 x q s) lam a b)
        (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x q lam a b) (x q)) ∧
      gPPWave4 H x * gPPWave4Inv H x = 1 ∧
      (∀ lam mu nu : Fin 4,
        koszul4 (gPPWave4Inv H x) (dgPPWave4 Hu Hx Hy x) lam mu nu = gammaPPWave4 Hu Hx Hy x lam mu nu) ∧
      (∀ mu nu : Fin 4,
        einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
            (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu =
          if mu = 0 ∧ nu = 0 then -(1 / 2 : ℝ) * (Hxx x + Hyy x) else 0) ∧
      ((∀ mu nu : Fin 4,
        einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu = 0) ↔ Hxx x + Hyy x = 0) ∧
      ricciScalar4 (gPPWave4Inv H x)
        (ricci4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x)) = 0 ∧
      (∀ dE : Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∀ p mu nu : Fin 4, (mu ≠ 0 ∨ nu ≠ 0) → dE p mu nu = 0) →
        (∀ mu nu : Fin 4, dE 1 mu nu = 0) →
        ∀ nu : Fin 4,
          divCov2Down4 (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
            (einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
              (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x)) dE nu = 0) ∧
      kretschmann4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
        (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) = 0) ∧
      (∀ (f f' f'' g g' g'' : ℝ → ℝ) (x : Fin 4 → ℝ),
        HasDerivAt f (f' (x 0)) (x 0) → HasDerivAt f' (f'' (x 0)) (x 0) →
        HasDerivAt g (g' (x 0)) (x 0) → HasDerivAt g' (g'' (x 0)) (x 0) →
        let H := H_ppQuad f g
        let Hu : (Fin 4 → ℝ) → ℝ := fun y => f' (y 0) * (y 2 ^ 2 - y 3 ^ 2) + g' (y 0) * (2 * y 2 * y 3)
        let Hx : (Fin 4 → ℝ) → ℝ := fun y => 2 * f (y 0) * y 2 + 2 * g (y 0) * y 3
        let Hy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f (y 0) * y 3) + 2 * g (y 0) * y 2
        let Huu : (Fin 4 → ℝ) → ℝ := fun y => f'' (y 0) * (y 2 ^ 2 - y 3 ^ 2) + g'' (y 0) * (2 * y 2 * y 3)
        let Hux : (Fin 4 → ℝ) → ℝ := fun y => 2 * f' (y 0) * y 2 + 2 * g' (y 0) * y 3
        let Huy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f' (y 0) * y 3) + 2 * g' (y 0) * y 2
        let Hxx : (Fin 4 → ℝ) → ℝ := fun y => 2 * f (y 0)
        let Hxy : (Fin 4 → ℝ) → ℝ := fun y => 2 * g (y 0)
        let Hyy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f (y 0))
        (∀ mu nu : Fin 4,
          einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
            (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu = 0) ∧
        kretschmann4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) = 0 ∧
        riemann4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) 1 2 0 2 = -(f (x 0)) ∧
        riemann4 (gammaPPWave4 Hu Hx Hy x) (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) 1 2 0 3 = -(g (x 0)))) ∧
    ((∀ (a ap app : ℝ → ℝ) (x : Fin 4 → ℝ),
      a (x 0) ≠ 0 → Real.sin (x 1) ≠ 0 → Real.sin (x 2) ≠ 0 →
      HasDerivAt a (ap (x 0)) (x 0) → HasDerivAt ap (app (x 0)) (x 0) →
      (∀ mu a' b' : Fin 4, HasDerivAt (fun s => gOS4 a (update4 x mu s) a' b')
        (dgOS4 a ap x mu a' b') (x mu)) ∧
      (∀ q lam a' b' : Fin 4, HasDerivAt (fun s => gammaOS4 a ap (update4 x q s) lam a' b')
        (dgammaOS4 a ap app x q lam a' b') (x q)) ∧
      gOS4 a x * gOS4Inv a x = 1 ∧
      (∀ lam mu nu : Fin 4, koszul4 (gOS4Inv a x) (dgOS4 a ap x) lam mu nu = gammaOS4 a ap x lam mu nu) ∧
      einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) 0 0 =
        3 * (ap (x 0) ^ 2 + 1) / a (x 0) ^ 2 ∧
      (∀ i : Fin 3,
        einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) i.succ i.succ =
          -(gOS4 a x i.succ i.succ * (2 * a (x 0) * app (x 0) + ap (x 0) ^ 2 + 1) / a (x 0) ^ 2)) ∧
      (∀ mu nu : Fin 4, mu ≠ nu →
        einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) mu nu = 0) ∧
      (∀ R_s : ℝ, ap (x 0) ^ 2 + 1 = R_s / a (x 0) → 2 * a (x 0) * app (x 0) + ap (x 0) ^ 2 + 1 = 0 →
        einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) 0 0 =
          3 * R_s / a (x 0) ^ 3 ∧
        (∀ mu nu : Fin 4, (mu ≠ 0 ∨ nu ≠ 0) →
          einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) mu nu = 0) ∧
        (∀ dE0 : ℝ, ∀ nu : Fin 4,
          divCov2Down4 (gOS4Inv a x) (gammaOS4 a ap x)
            (einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x))
            (fun p m n => if p = 0 ∧ m = 0 ∧ n = 0 then dE0 else 0) nu =
            if nu = 0 then -(dE0 + 3 * (ap (x 0) / a (x 0)) * (3 * R_s / a (x 0) ^ 3)) else 0))) ∧
      (∀ a0 : ℝ, 0 < a0 →
        a_cycloid_OS a0 0 = a0 ∧
        a_cycloid_OS a0 Real.pi = 0 ∧
        tau_cycloid_OS a0 0 = 0 ∧
        tau_cycloid_OS a0 Real.pi = (Real.pi / 2) * a0 ∧
        (∀ eta : ℝ,
          HasDerivAt (a_cycloid_OS a0) (-(a0 / 2) * Real.sin eta) eta ∧
          HasDerivAt (tau_cycloid_OS a0) ((a0 / 2) * (1 + Real.cos eta)) eta ∧
          (0 < eta → eta < Real.pi →
            0 < a_cycloid_OS a0 eta ∧
            let ap_val := (-(a0 / 2) * Real.sin eta) / ((a0 / 2) * (1 + Real.cos eta))
            let app_val := (-2 : ℝ) / (a0 * (1 + Real.cos eta) ^ 2)
            ap_val ^ 2 + 1 = a0 / a_cycloid_OS a0 eta ∧
            2 * a_cycloid_OS a0 eta * app_val + ap_val ^ 2 + 1 = 0)))) := by
  refine ⟨fun hg hgi hi hdg hd2g hd2gc hd3gs hd3g12 hd3g23 h1 h2 h3 =>
      bianchi_contracted_hasDerivAt hg hgi hi hdg hd2g hd2gc hd3gs hd3g12 hd3g23 h1 h2 h3,
    fun r0 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr
      α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr x hr0 hx1 hs h1t h1r h2t h2r h3t h3r =>
      bianchi_gSphTD4_hasDerivAt r0 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr
        α_ttt α_ttr α_trr α_rrr β_ttt β_ttr β_trr β_rrr x hr0 hx1 hs h1t h1r h2t h2r h3t h3r,
    ⟨fun N Nt Ntt Nx Ntx Nxx gam3 gam3Inv dgam_t dgam_tt dgam_x dgam_tx dgam_xx
        hN hg3 hg3i hi3 hdt hdx hdtx =>
      adm_constraints_abstract N Nt Ntt Nx Ntx Nxx gam3 gam3Inv dgam_t dgam_tt
        dgam_x dgam_tx dgam_xx hN hg3 hg3i hi3 hdt hdx hdtx,
      fun α β a_t ar bt br att atr arr btt btr brr r θ hr hs =>
        adm_gSphTD4_instantiation α β a_t ar bt br att atr arr btt btr brr r θ hr hs,
      fun G M x hG hM hx1 hs =>
        adm_gPG4_nonzero_shift hG hM hx1 hs⟩,
    ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro p x hx0
    have hl := einstein4_gKasner4_laws (p := p) hx0
    exact ⟨dgKasner4_hasDerivAt hx0, dgammaKasner4_hasDerivAt hx0,
      gKasner4_mul_inv hx0, koszul4_gKasner4_eq hx0, hl.1, hl.2⟩
  · let p1 : Fin 3 → ℝ := ![-(1 / 3 : ℝ), 2 / 3, 2 / 3]
    let p2 : Fin 3 → ℝ := ![-(2 / 7 : ℝ), 3 / 7, 6 / 7]
    have hp1_1 : p1 0 + p1 1 + p1 2 = 1 := by dsimp [p1]; norm_num
    have hp1_2 : p1 0 ^ 2 + p1 1 ^ 2 + p1 2 ^ 2 = 1 := by dsimp [p1]; norm_num
    have hp2_1 : p2 0 + p2 1 + p2 2 = 1 := by dsimp [p2]; norm_num
    have hp2_2 : p2 0 ^ 2 + p2 1 ^ 2 + p2 2 ^ 2 = 1 := by dsimp [p2]; norm_num
    have hpow4 : Tendsto (fun t : ℝ => t ^ 4) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Tendsto (fun t : ℝ => t ^ 4) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 4)) :=
          (continuous_pow 4).continuousAt.tendsto
        rw [zero_pow (by norm_num : 4 ≠ 0)] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun t ht => Set.mem_Ioi.mpr (pow_pos ht 4)
    have hblow1 : Tendsto (fun t : ℝ => -(16 * p1 0 * p1 1 * p1 2 / t ^ 4)) (𝓝[>] 0) atTop := by
      have hval : -(16 * p1 0 * p1 1 * p1 2) = 64 / 27 := by dsimp [p1]; norm_num
      have heq : (fun t : ℝ => -(16 * p1 0 * p1 1 * p1 2 / t ^ 4)) =
          fun t : ℝ => (64 / 27 : ℝ) * (t ^ 4)⁻¹ := by
        ext t; rw [← hval]; ring
      rw [heq]
      exact (tendsto_inv_nhdsGT_zero.comp hpow4).const_mul_atTop (by norm_num : (0 : ℝ) < 64 / 27)
    have hblow2 : Tendsto (fun t : ℝ => -(16 * p2 0 * p2 1 * p2 2 / t ^ 4)) (𝓝[>] 0) atTop := by
      have hval : -(16 * p2 0 * p2 1 * p2 2) = 576 / 343 := by dsimp [p2]; norm_num
      have heq : (fun t : ℝ => -(16 * p2 0 * p2 1 * p2 2 / t ^ 4)) =
          fun t : ℝ => (576 / 343 : ℝ) * (t ^ 4)⁻¹ := by
        ext t; rw [← hval]; ring
      rw [heq]
      exact (tendsto_inv_nhdsGT_zero.comp hpow4).const_mul_atTop (by norm_num : (0 : ℝ) < 576 / 343)
    exact ⟨⟨hp1_1, hp1_2⟩, ⟨hp2_1, hp2_2⟩, hblow1, hblow2⟩
  · intro G M Mp Mpp x hx1 hs hM hMp
    have hl := einstein4_gVaidya4_laws (G := G) hx1 hs hM hMp
    exact ⟨dgVaidya4_hasDerivAt hx1 hM, dgammaVaidya4_hasDerivAt hx1 hs hM hMp,
      gVaidya4_mul_inv hx1 hs, koszul4_gVaidya4_eq hx1 hs, hl⟩
  · intro H Hu Hx Hy Huu Hux Huy Hxx Hxy Hyy x
      hHu hHv hHx hHy hHuu hHux0 hHuy0 hv_u hv_x hv_y hHux2 hHxx hHxy2 hHuy3 hHxy3 hHyy
    have hl := einstein4_gPPWave4_laws H Hu Hx Hy Huu Hux Huy Hxx Hxy Hyy x
    exact ⟨dgPPWave4_hasDerivAt hHu hHv hHx hHy,
      dgammaPPWave4_hasDerivAt hHuu hHux0 hHuy0 hv_u hv_x hv_y hHux2 hHxx hHxy2 hHuy3 hHxy3 hHyy,
      gPPWave4_mul_inv H x, koszul4_gPPWave4_eq H Hu Hx Hy x,
      hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2⟩
  · intro f f' f'' g g' g'' x hf1 hf2 hg1 hg2
    have hq := H_ppQuad_laws f f' f'' g g' g'' x hf1 hf2 hg1 hg2
    exact ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩
  · intro a ap app x ha hs1 hs2 ha_der hap_der
    have hl := einstein4_gOS4_laws (a := a) (ap := ap) (app := app) ha hs1 hs2
    exact ⟨dgOS4_hasDerivAt ha_der, dgammaOS4_hasDerivAt ha hs1 hs2 ha_der hap_der,
      gOS4_mul_inv ha hs1 hs2, koszul4_gOS4_eq ha hs1 hs2, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.2⟩
  · exact fun a0 ha0 => cycloid_OS_collapse_laws ha0

/-- **Bundled Master Theorem (`Singularities_And_Dynamical4DEinstein_master`, `CRY-180` + `CRY-143`, `shape, not a result`):**
Packages the core headline results of Theorems 1 and 2 into one clean-crystal summary:
1. **`4D` Schwarzschild Interior + Exterior & Horizon-Regular `gPG4` (`CRY-180`, BX §3.8.1):**
   On both exterior `R > 2 G M` and interior `0 < R < 2 G M` (`g_00 > 0, g_11 < 0`), `einstein4 = 0`,
   `kretschmann4 = 48 G^2 M^2 / R^6 -> +infty` as `R -> 0+`, whereas horizon-regular `gPG4` has
   nonzero determinant and finite `K = 3 / (4 G^4 M^4)` at `R = 2 G M`, with finite proper radial
   infall time `tau_fall = (pi / 2) R_0^{3/2} / sqrt(2 G M)`.
2. **Inhomogeneous `U_Cayley dt (H_PG v)` & `864`-Site `FCC12` Lichnerowicz PDE (`CRY-180`, BX §3.8.2-3.8.3):**
   Unconditional unitarity and universal density ceiling `siteDensityPG <= 1` for arbitrary
   inhomogeneous profiles `v : Fin N -> R`, `P_WH` two-sided intertwining, Bloch dispersion
   `E_pm(k) = v sin k +- 2 |sin(k/2)|`, and unique strictly positive bounded solutions on all `864`
   sites of `FCC12` for both the `m^2`-screened and CMC `c_K psi^5` `p = -7` Lichnerowicz PDEs,
   paired with `omegaFCC <= 2`.
3. **Dynamical `4D` Einstein Equations (`CRY-143` / `EIN-063`):**
   Exact `4D` contracted Bianchi identity `divCov2Down4 = 0` on general `C^3` metrics and `gSphTD4(t, r)`,
   exact `3+1` ADM Hamiltonian and Momentum constraints on general `(N, gamma_ij)`, `gSphTD4(t, r)`,
   and nonzero-shift `gPG4`, plus exact nonlinear dynamical `4D` Kasner vacuum, Vaidya radiating
   null-dust, nonlinear `pp`-wave, and `k = +1` Oppenheimer-Snyder collapsing dust solutions. -/
theorem Singularities_And_Dynamical4DEinstein_master :
    (∀ (G M : ℝ) (x : Fin 4 → ℝ), 0 < G → 0 < M → 0 < x 1 → fSchw G M (x 1) ≠ 0 → Real.sin (x 2) ≠ 0 →
      (2 * G * M < x 1 → gSchw4 G M x 0 0 < 0 ∧ 0 < gSchw4 G M x 1 1) ∧
      (x 1 < 2 * G * M → 0 < gSchw4 G M x 0 0 ∧ gSchw4 G M x 1 1 < 0) ∧
      (∀ mu nu : Fin 4,
        einstein4 (gSchw4 G M x) (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) mu nu = 0) ∧
      kretschmann4 (gSchw4 G M x) (gSchw4Inv G M x) (gammaSchw4 G M x) (dgammaSchw4 G M x) =
        48 * G ^ 2 * M ^ 2 / x 1 ^ 6) ∧
    (∀ (G M : ℝ) (x : Fin 4 → ℝ), 0 < G → 0 < M → 0 < x 1 → Real.sin (x 2) ≠ 0 →
      (gPG4 G M x).det ≠ 0 ∧
      (∀ mu nu : Fin 4,
        einstein4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) mu nu = 0) ∧
      (x 1 = 2 * G * M →
        kretschmann4 (gPG4 G M x) (gPG4Inv G M x) (gammaPG4 G M x) (dgammaPG4 G M x) =
          3 / (4 * (G * M) ^ 4))) ∧
    (∀ G M R0 : ℝ, 0 < G → 0 < M → 0 < R0 →
      R_cycloid R0 0 = R0 ∧ R_cycloid R0 Real.pi = 0 ∧
      tau_cycloid G M R0 Real.pi = tau_fall G M R0 ∧ 0 < tau_fall G M R0) ∧
    (∀ (N : ℕ) (dt : ℝ) (v : Fin N → ℝ) (ψ₀ : Fin N × Fin 2 → ℂ),
      U_Cayley dt (H_PG v) * (U_Cayley dt (H_PG v))ᴴ = 1 ∧
      (∀ t : ℕ, cNormSq (psiPGOrbit dt v ψ₀ t) = cNormSq ψ₀) ∧
      (cNormSq ψ₀ ≤ 1 → ∀ (t : ℕ) (x : Fin N), siteDensityPG (psiPGOrbit dt v ψ₀ t) x ≤ 1) ∧
      ((∀ x : Fin N, v (Fin.rev x) = -v x) → ∀ t : ℕ,
        P_WH N *ᵥ psiPGOrbit dt v ψ₀ t = psiPGOrbit dt v (P_WH N *ᵥ ψ₀) t)) ∧
    (Fintype.card FCC12 = 864 ∧
      (∀ (m : ℝ) (rho_loc sigma : FCC12 → ℝ), m ≠ 0 →
        (∀ x : FCC12, 0 ≤ rho_loc x) → (∀ x : FCC12, 0 ≤ sigma x) →
        (∃! ψ : FCC12 → ℝ, (∀ x : FCC12, 0 < ψ x) ∧
          (∀ x : FCC12, (-lapFCC ψ) x + m ^ 2 * ψ x = m ^ 2 + rho_loc x + sigma x * ψ x ^ (-7 : ℤ))) ∧
        (∀ ψ : FCC12 → ℝ, (∀ x : FCC12, 0 < ψ x) →
          (∀ x : FCC12, (-lapFCC ψ) x + m ^ 2 * ψ x = m ^ 2 + rho_loc x + sigma x * ψ x ^ (-7 : ℤ)) →
          ∀ x : FCC12, 1 ≤ ψ x ∧ ψ x ≤ lichBound m rho_loc sigma)) ∧
      (∀ (c_K : ℝ) (rho_loc sigma : FCC12 → ℝ), 0 < c_K →
        (∀ x : FCC12, 0 ≤ rho_loc x) → (∀ x : FCC12, 0 ≤ sigma x) →
        (∃! ψ : FCC12 → ℝ, (∀ x : FCC12, 0 < ψ x) ∧
          (∀ x : FCC12, (-lapFCC ψ) x + c_K * ψ x ^ 5 = c_K + rho_loc x + sigma x * ψ x ^ (-7 : ℤ))) ∧
        (∀ ψ : FCC12 → ℝ, (∀ x : FCC12, 0 < ψ x) →
          (∀ x : FCC12, (-lapFCC ψ) x + c_K * ψ x ^ 5 = c_K + rho_loc x + sigma x * ψ x ^ (-7 : ℤ)) →
          ∀ x : FCC12, 1 ≤ ψ x ∧ ψ x ≤ lichCMCBound c_K rho_loc sigma)) ∧
      (∀ kx ky kz : ℝ, omegaFCC kx ky kz ≤ 2)) ∧
    ((∀ {g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
        {dg_fn : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
        {d2g_fn : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
        {d3g_x : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
        {x : Fin 4 → ℝ},
      (∀ (y : Fin 4 → ℝ) (a b : Fin 4), g y a b = g y b a) →
      (∀ (y : Fin 4 → ℝ) (a b : Fin 4), gInv y a b = gInv y b a) →
      (∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), g (update4 x p s) * gInv (update4 x p s) = 1) →
      (∀ (y : Fin 4 → ℝ) (q a b : Fin 4), dg_fn y q a b = dg_fn y q b a) →
      (∀ (y : Fin 4 → ℝ) (q r a b : Fin 4), d2g_fn y q r a b = d2g_fn y q r b a) →
      (∀ q r a b : Fin 4, d2g_fn x q r a b = d2g_fn x r q a b) →
      (∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x p q r b a) →
      (∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x q p r a b) →
      (∀ p q r a b : Fin 4, d3g_x p q r a b = d3g_x p r q a b) →
      (∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ a b : Fin 4,
        HasDerivAt (fun u => g (update4 x p u) a b) (dg_fn (update4 x p s) p a b) s) →
      (∀ p : Fin 4, ∀ᶠ s in 𝓝 (x p), ∀ q a b : Fin 4,
        HasDerivAt (fun u => dg_fn (update4 x p u) q a b) (d2g_fn (update4 x p s) p q a b) s) →
      (∀ p q r a b : Fin 4,
        HasDerivAt (fun u => d2g_fn (update4 x p u) q r a b) (d3g_x p q r a b) (x p)) →
      ∀ nu : Fin 4,
        divCov2Down4 (gInv x) (koszul4 (gInv x) (dg_fn x))
          (einstein4 (g x) (gInv x) (koszul4 (gInv x) (dg_fn x))
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x)))
          (deinstein4 (g x) (gInv x) (dg_fn x) (dgInvOfDg (gInv x) (dg_fn x))
            (koszul4 (gInv x) (dg_fn x))
            (dkoszul4 (gInv x) (dg_fn x) (d2g_fn x))
            (d2koszul4 (gInv x) (dg_fn x) (d2g_fn x) d3g_x)) nu = 0) ∧
      (∀ (N Nt Ntt : ℝ) (Nx Ntx : Fin 3 → ℝ) (Nxx : Matrix (Fin 3) (Fin 3) ℝ)
        (gam3 gam3Inv dgam_t dgam_tt : Matrix (Fin 3) (Fin 3) ℝ)
        (dgam_x dgam_tx : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
        (dgam_xx : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ),
        N ≠ 0 →
        (∀ i j : Fin 3, gam3 i j = gam3 j i) →
        (∀ i j : Fin 3, gam3Inv i j = gam3Inv j i) →
        gam3 * gam3Inv = 1 →
        (∀ i j : Fin 3, dgam_t i j = dgam_t j i) →
        (∀ k i j : Fin 3, dgam_x k i j = dgam_x k j i) →
        (∀ k i j : Fin 3, dgam_tx k i j = dgam_tx k j i) →
        let g4 := gADM0 N gam3; let g4Inv := gADM0Inv N gam3Inv
        let dg4 := dgADM0 N Nt Nx dgam_t dgam_x
        let d2g4 := d2gADM0 N Nt Ntt Nx Ntx Nxx dgam_t dgam_tt dgam_x dgam_tx dgam_xx
        let G4 := einstein4 g4 g4Inv (koszul4 g4Inv dg4) (dkoszul4 g4Inv dg4 d2g4)
        let K := extrinsicK0 N dgam_t; let dK_x := dExtrinsicK0_x N Nx dgam_t dgam_tx
        let dg3Inv := dgInv3OfDg gam3Inv dgam_x; let gam3Chr := koszul3 gam3Inv dgam_x
        let dgam3Chr := dkoszul3 gam3Inv dgam_x dgam_xx
        let Rsc3 := ricciScalar3 gam3Inv (ricci3 gam3Chr dgam3Chr); let n := nUnitADM0 N
        2 * ∑ mu : Fin 4, ∑ nu : Fin 4, n mu * n nu * G4 mu nu =
          Rsc3 + admKTrace gam3Inv K ^ 2 - admKSq gam3Inv K ∧
        (∀ i : Fin 3, -∑ mu : Fin 4, n mu * G4 mu i.succ =
          admMomDiv gam3Inv dg3Inv gam3Chr K dK_x i)) ∧
      (∀ (p : Fin 3 → ℝ) (x : Fin 4 → ℝ), 0 < x 0 →
        p 0 + p 1 + p 2 = 1 → p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 →
        (∀ mu nu : Fin 4,
          einstein4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) mu nu = 0) ∧
        kretschmann4 (gKasner4 p x) (gKasner4Inv p x) (gammaKasner4 p x) (dgammaKasner4 p x) =
          -(16 * p 0 * p 1 * p 2 / x 0 ^ 4)) ∧
      (∀ (G : ℝ) (M Mp Mpp : ℝ → ℝ) (x : Fin 4 → ℝ),
        x 1 ≠ 0 → Real.sin (x 2) ≠ 0 →
        HasDerivAt M (Mp (x 0)) (x 0) → HasDerivAt Mp (Mpp (x 0)) (x 0) →
        (∀ mu nu : Fin 4,
          einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
              (dgammaVaidya4 G M Mp Mpp x) mu nu =
            8 * Real.pi * G * T_nullVaidya (Mp (x 0)) (x 1) mu nu) ∧
        (∀ nu : Fin 4,
          divCov2Down4 (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
            (einstein4 (gVaidya4 G M x) (gVaidya4Inv G M x) (gammaVaidya4 G M Mp x)
              (dgammaVaidya4 G M Mp Mpp x))
            (deinsteinVaidya4 G Mp Mpp x) nu = 0)) ∧
      (∀ (f f' f'' g g' g'' : ℝ → ℝ) (x : Fin 4 → ℝ),
        HasDerivAt f (f' (x 0)) (x 0) → HasDerivAt f' (f'' (x 0)) (x 0) →
        HasDerivAt g (g' (x 0)) (x 0) → HasDerivAt g' (g'' (x 0)) (x 0) →
        let H := H_ppQuad f g
        let Hu : (Fin 4 → ℝ) → ℝ := fun y => f' (y 0) * (y 2 ^ 2 - y 3 ^ 2) + g' (y 0) * (2 * y 2 * y 3)
        let Hx : (Fin 4 → ℝ) → ℝ := fun y => 2 * f (y 0) * y 2 + 2 * g (y 0) * y 3
        let Hy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f (y 0) * y 3) + 2 * g (y 0) * y 2
        let Huu : (Fin 4 → ℝ) → ℝ := fun y => f'' (y 0) * (y 2 ^ 2 - y 3 ^ 2) + g'' (y 0) * (2 * y 2 * y 3)
        let Hux : (Fin 4 → ℝ) → ℝ := fun y => 2 * f' (y 0) * y 2 + 2 * g' (y 0) * y 3
        let Huy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f' (y 0) * y 3) + 2 * g' (y 0) * y 2
        let Hxx : (Fin 4 → ℝ) → ℝ := fun y => 2 * f (y 0)
        let Hxy : (Fin 4 → ℝ) → ℝ := fun y => 2 * g (y 0)
        let Hyy : (Fin 4 → ℝ) → ℝ := fun y => -(2 * f (y 0))
        (∀ mu nu : Fin 4,
          einstein4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
            (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) mu nu = 0) ∧
        kretschmann4 (gPPWave4 H x) (gPPWave4Inv H x) (gammaPPWave4 Hu Hx Hy x)
          (dgammaPPWave4 Huu Hux Huy Hxx Hxy Hyy x) = 0) ∧
      (∀ (a ap app : ℝ → ℝ) (x : Fin 4 → ℝ) (R_s : ℝ),
        a (x 0) ≠ 0 → Real.sin (x 1) ≠ 0 → Real.sin (x 2) ≠ 0 →
        HasDerivAt a (ap (x 0)) (x 0) → HasDerivAt ap (app (x 0)) (x 0) →
        ap (x 0) ^ 2 + 1 = R_s / a (x 0) → 2 * a (x 0) * app (x 0) + ap (x 0) ^ 2 + 1 = 0 →
        einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) 0 0 =
          3 * R_s / a (x 0) ^ 3 ∧
        (∀ mu nu : Fin 4, (mu ≠ 0 ∨ nu ≠ 0) →
          einstein4 (gOS4 a x) (gOS4Inv a x) (gammaOS4 a ap x) (dgammaOS4 a ap app x) mu nu = 0))) := by
  have h1 := Singularities_InteriorSchwarzschildKretschmann_InhomogeneousUCayley_And_FCC12LichnerowiczPDE_CRY180
  have h2 := EinsteinInTime_4DContractedBianchi_KasnerVacuum_VaidyaRadiating_And_NonlinearPPWave_CRY143
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro G M x hG hM hx1 hf hs
    have hS := h1.1 G M x hG hM hx1 hf hs
    exact ⟨hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩
  · intro G M x hG hM hx1 hs
    have hP := h1.2.2.1 G M x hG hM hx1 hs
    exact ⟨hP.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2⟩
  · intro G M R0 hG hM hR0
    have hC := h1.2.2.2.1 G M R0 hG hM hR0
    exact ⟨hC.1, hC.2.1, hC.2.2.2.1, hC.2.2.2.2.1⟩
  · intro N dt v ψ₀
    have hW := h1.2.2.2.2.1.1 N dt v ψ₀
    refine ⟨hW.1, hW.2.2.1, hW.2.2.2.1, fun hodd t => ?_⟩
    by_cases hN : N = 0
    · subst hN
      funext ⟨⟨i, hi⟩, _⟩
      exact absurd hi (Nat.not_lt_zero i)
    · exact (hW.2.2.2.2 hodd t ⟨0, Nat.pos_of_ne_zero hN⟩).1
  · have hL := h1.2.2.2.2.2
    exact ⟨hL.1, hL.2.1, hL.2.2.1, fun kx ky kz => (hL.2.2.2.1 kx ky kz).2.2⟩
  · intro g gInv dg_fn d2g_fn d3g_x x hg hgi hi hdg hd2g hd2gc hd3gs hd3g12 hd3g23 h1d h2d h3d nu
    exact (h2.1 hg hgi hi hdg hd2g hd2gc hd3gs hd3g12 hd3g23 h1d h2d h3d).2 nu
  · intro N Nt Ntt Nx Ntx Nxx gam3 gam3Inv dgam_t dgam_tt dgam_x dgam_tx dgam_xx
        hN hg3 hg3i hi3 hdt hdx hdtx
    have hA := h2.2.2.1.1 N Nt Ntt Nx Ntx Nxx gam3 gam3Inv dgam_t dgam_tt
      dgam_x dgam_tx dgam_xx hN hg3 hg3i hi3 hdt hdx hdtx
    exact ⟨hA.2.1, hA.2.2⟩
  · intro p x hx0 hS1 hS2
    have hK := (h2.2.2.2.1.1 p x hx0).2.2.2.2.2 hS1 hS2
    exact ⟨hK.1, hK.2.2.2⟩
  · intro G M Mp Mpp x hx1 hs hM hMp
    have hV := h2.2.2.2.2.1 G M Mp Mpp x hx1 hs hM hMp
    exact ⟨hV.2.2.2.2.1, hV.2.2.2.2.2.2.2.2⟩
  · intro f f' f'' g g' g'' x hf1 hf2 hg1 hg2
    have hQ := h2.2.2.2.2.2.1.2 f f' f'' g g' g'' x hf1 hf2 hg1 hg2
    exact ⟨hQ.1, hQ.2.1⟩
  · intro a ap app x R_s ha hs1 hs2 ha_der hap_der hFr1 hFr2
    have hO := (h2.2.2.2.2.2.2.1 a ap app x ha hs1 hs2 ha_der hap_der).2.2.2.2.2.2.2 R_s hFr1 hFr2
    exact ⟨hO.1, hO.2.1⟩

end Reached.SingularitiesFCC12LichnerowiczAndDynamical4DEinstein

#print axioms Reached.SingularitiesFCC12LichnerowiczAndDynamical4DEinstein.Singularities_InteriorSchwarzschildKretschmann_InhomogeneousUCayley_And_FCC12LichnerowiczPDE_CRY180
#print axioms Reached.SingularitiesFCC12LichnerowiczAndDynamical4DEinstein.EinsteinInTime_4DContractedBianchi_KasnerVacuum_VaidyaRadiating_And_NonlinearPPWave_CRY143
#print axioms Reached.SingularitiesFCC12LichnerowiczAndDynamical4DEinstein.Singularities_And_Dynamical4DEinstein_master
