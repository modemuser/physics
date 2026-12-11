import Mathlib
import Physics.SpaceTime.Core
import Reached.SpecialRelativity
import Reached.NewtonAndRedshift
import Reached.SchwarzschildAndEinstein
import Reached.HorizonInversionAndLatticeTurnaround
import Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi
import Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

/-!
# 3D Non-Spherical Static Einstein (`CRY-069`), First-Order `HasDerivAt` Linearization (`CRY-070`), Einstein-Infeld-Hoffmann (`CRY-071`), and Fresnel Drag

**Records:** CRY-069, CRY-070, CRY-071, CRY-072, CRY-143, CRY-500
**Shows:**
- **`Static3DEinstein_ConformalHamiltonian_MajumdarPapapetrou16Comp_And_FCC12_CRY069` (`CRY-069`):**
- Arbitrary non-spherical `3D` conformally flat static metric `ds^2 = -N(x,y,z)^2 dt^2 + psi(x,y,z)^4 (dx^2 + dy^2 + dz^2)` (`gConf3D`, `dgConf3D`, `gammaConf3D`, `dgammaConf3D`), `HasDerivAt` coordinate derivative links, exact `64`-entry Koszul match `koszul4 = gammaConf3D`, nontrivial vanishing of all momentum.
- Exact `16`-component multi-body Majumdar-Papapetrou electrovacuum (`G_{mu nu} = 8 pi T^{EM}_{mu nu}`, `R = 0`, `8 pi T^{EM}_{00} = |grad phi|^2 / psi^4`) for arbitrary harmonic `U > 0` (`N = U^{-1}`, `psi = sqrt U`, `phi = U^{-1}`), verified with chain-rule `HasDerivAt` identities and instantiated explicitly on an.
- Linearized static shift momentum constraint `G^{(1)}_{0i} = -(1/2) Delta_3 beta_i + (1/2) d_i(div_3 beta)` and `864`-site `FCC12` multi-source Poisson superposition `-lapFCC phi = 12 (rho - mean(rho))`, exact discrete Green energy identity `sum phi (-lapFCC phi) = (1/2) sum (d0FCC phi)^2 >= 0`, and linear-field.
- **`FirstOrderEinstein_HasDerivAtLinearization_HarmonicWave_And_FCC12_CRY070` (`CRY-070`):**
**Does not show:**
- Beyond-1st-order dynamical ADM time evolution (`CRY-143`) and nonlinear `FCC12` dynamics are not derived here; `L1Boost4` is strictly `O(w)` with `O(w^2)` terms; on compact `FCC12` (`864` sites), zero-mean torus neutrality subtracts `mean(rho)`; point-particle EIH regularization is replaced by smooth dust and the.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Static3DEinsteinLinearizedEIHAndFresnelDrag] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/SingularitiesFCC12LichnerowiczAndDynamical4DEinstein, Reached/Static3DEinsteinLinearizedEIHAndFresnelDrag] is a top-down target specification (continuum GR/QFT/thermo.
**Rests on:** none (mathematics only)
-/

namespace Reached.Static3DEinsteinLinearizedEIHAndFresnelDrag

open Physics.SpaceTime Physics.Particles

open Matrix BigOperators Filter Topology
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Reached.CoulombAndPeierls
open Reached.DiscreteMaxwellFCC
open Reached.NewtonAndRedshift
open ClassicGRKerrRNBirkhoffAndPlanckLocking (koszul4 ricci4 ricciScalar4 einstein4 maxwellTEM4)

/-! ## §0. Core Finite-Index, Coordinate-Update, & Calculus Helpers -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_zero_or_succ (x : Fin 4) : x = 0 ∨ ∃ k : Fin 3, x = k.succ := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩

private lemma const_all_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f 0 x) (x y : ℝ) : f x = f y := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  rcases le_total y x with hle | hle
  · exact constant_of_has_deriv_right_zero hcont.continuousOn
      (fun z _ => (hf z).hasDerivWithinAt) x ⟨hle, le_rfl⟩
  · exact (constant_of_has_deriv_right_zero hcont.continuousOn
      (fun z _ => (hf z).hasDerivWithinAt) y ⟨hle, le_rfl⟩).symm

/-- Update coordinate `i` of a `3D` vector `x` to `s`. -/
def update3 (x : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : Fin 3 → ℝ :=
  fun j => if j = i then s else x j

@[simp]
private lemma update3_self (x : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    update3 x i s i = s := by
  simp [update3]

@[simp]
private lemma update3_of_ne (x : Fin 3 → ℝ) {i j : Fin 3} (h : j ≠ i) (s : ℝ) :
    update3 x i s j = x j := by
  simp [update3, h]

private lemma update3_eq_self (x : Fin 3 → ℝ) (i : Fin 3) :
    update3 x i (x i) = x := by
  ext j
  by_cases h : j = i <;> simp [update3, h]

private lemma hasDerivAt_dot3R {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (f' i) t)
    (hg : ∀ i : Fin 3, HasDerivAt (fun s => g s i) (g' i) t) :
    HasDerivAt (fun s => dot3R (f s) (g s)) (dot3R f' (g t) + dot3R (f t) g') t := by
  have h0 := (hf 0).fun_mul (hg 0)
  have h1 := (hf 1).fun_mul (hg 1)
  have h2 := (hf 2).fun_mul (hg 2)
  have hsum := (h0.fun_add h1).fun_add h2
  have hfun : (fun s => dot3R (f s) (g s)) =
      (fun s => (f s 0 * g s 0 + f s 1 * g s 1) + f s 2 * g s 2) := by
    funext s; unfold dot3R; rw [Fin.sum_univ_three]
  have hval : (f' 0 * g t 0 + f t 0 * g' 0 + (f' 1 * g t 1 + f t 1 * g' 1)) +
      (f' 2 * g t 2 + f t 2 * g' 2) = dot3R f' (g t) + dot3R (f t) g' := by
    unfold dot3R; simp only [Fin.sum_univ_three]; ring
  rw [hfun, ← hval]
  exact hsum

private lemma dot3R_self_pos_of_ne {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < dot3R u u := by
  have hnn : 0 ≤ dot3R u u := by
    unfold dot3R; rw [Fin.sum_univ_three]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  refine lt_of_le_of_ne hnn ?_
  intro h0
  apply hu
  funext i
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0 := by
    have hs : dot3R u u = 0 := h0.symm
    unfold dot3R at hs; rw [Fin.sum_univ_three, ← sq, ← sq, ← sq] at hs
    exact hs
  have h00 : u 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
  have h01 : u 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
  have h02 : u 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
  fin_cases i
  · exact h00
  · exact h01
  · exact h02


/-! ## §1. 3D Non-Spherical Static Conformal Einstein, Majumdar-Papapetrou, & `FCC12` (`CRY-069`) -/

/-- General `3D` conformally flat static metric `diag(-N^2, psi^4, psi^4, psi^4)`. -/
noncomputable def gConf3D (N ψ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(N ^ 2), ψ ^ 4, ψ ^ 4, ψ ^ 4]

/-- Inverse `3D` conformally flat static metric `diag(-N^{-2}, psi^{-4}, psi^{-4}, psi^{-4})`. -/
noncomputable def gConf3DInv (N ψ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(N ^ 2)⁻¹, (ψ ^ 4)⁻¹, (ψ ^ 4)⁻¹, (ψ ^ 4)⁻¹]

/-- Coordinate partial derivatives `d_a gConf3D` (`a = 0` is `0`, `a = i + 1` uses `dN i, dψ i`). -/
noncomputable def dgConf3D (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.cases 0 fun i =>
    Matrix.diagonal ![-2 * N * dN i, 4 * ψ ^ 3 * dψ i, 4 * ψ ^ 3 * dψ i, 4 * ψ ^ 3 * dψ i]

/-- Explicit Christoffel connection `Gamma^lam_{mu nu}` of the `3D` conformally flat static metric. -/
noncomputable def gammaConf3D (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.cases
    (Matrix.of fun mu nu =>
      Fin.cases (Fin.cases 0 (fun j => dN j / N) nu)
        (fun i => Fin.cases (dN i / N) (fun _ => 0) nu) mu)
    (fun k => Matrix.of fun mu nu =>
      Fin.cases (Fin.cases (N * dN k / ψ ^ 4) (fun _ => 0) nu)
        (fun i => Fin.cases 0 (fun j =>
          (2 / ψ) * ((if j = k then dψ i else 0) +
            (if i = k then dψ j else 0) - (if i = j then dψ k else 0))) nu) mu)

/-- Coordinate partial derivatives `d_a Gamma^lam_{mu nu}` of `gammaConf3D`. -/
noncomputable def dgammaConf3D (N ψ : ℝ) (dN dψ : Fin 3 → ℝ)
    (ddN ddψ : Fin 3 → Fin 3 → ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.cases (fun _ => 0)
    (fun a =>
      Fin.cases
        (Matrix.of fun mu nu =>
          Fin.cases (Fin.cases 0 (fun j => (N * ddN a j - dN a * dN j) / N ^ 2) nu)
            (fun i => Fin.cases ((N * ddN a i - dN a * dN i) / N ^ 2) (fun _ => 0) nu) mu)
        (fun k => Matrix.of fun mu nu =>
          Fin.cases (Fin.cases ((dN a * dN k + N * ddN a k) / ψ ^ 4 -
              4 * N * dN k * dψ a / ψ ^ 5) (fun _ => 0) nu)
            (fun i => Fin.cases 0 (fun j =>
              (2 / ψ) * ((if j = k then ddψ a i else 0) +
                (if i = k then ddψ a j else 0) - (if i = j then ddψ a k else 0)) -
              (2 * dψ a / ψ ^ 2) * ((if j = k then dψ i else 0) +
                (if i = k then dψ j else 0) - (if i = j then dψ k else 0))) nu) mu))

/-- Trace of a `3 x 3` spatial Hessian `dd 0 0 + dd 1 1 + dd 2 2`. -/
def lap3Sym (dd : Fin 3 → Fin 3 → ℝ) : ℝ :=
  dd 0 0 + dd 1 1 + dd 2 2

/-- General electrostatic `2`-form `F_{0,i+1} = dphi i`, `F_{i+1,0} = -dphi i`. -/
def F_elec3D (dφ : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, dφ 0, dφ 1, dφ 2;
     -dφ 0, 0, 0, 0;
     -dφ 1, 0, 0, 0;
     -dφ 2, 0, 0, 0]

/-- Majumdar-Papapetrou lapse first partial `d_i (U^{-1}) = -dU_i / U^2`. -/
noncomputable def dN_MP (U : ℝ) (dU : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -dU i / U ^ 2

/-- Majumdar-Papapetrou lapse second partial `d_i d_j (U^{-1})`. -/
noncomputable def ddN_MP (U : ℝ) (dU : Fin 3 → ℝ) (ddU : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  -ddU i j / U ^ 2 + 2 * dU i * dU j / U ^ 3

/-- Majumdar-Papapetrou conformal factor first partial `d_i (sqrt U) = dU_i / (2 sqrt U)`. -/
noncomputable def dpsi_MP (U : ℝ) (dU : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  dU i / (2 * Real.sqrt U)

/-- Majumdar-Papapetrou conformal factor second partial `d_i d_j (sqrt U)`. -/
noncomputable def ddpsi_MP (U : ℝ) (dU : Fin 3 → ℝ) (ddU : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ddU i j / (2 * Real.sqrt U) - dU i * dU j / (4 * U * Real.sqrt U)

/-- First partial `d_i (1 / |x - c|)`. -/
noncomputable def d1InvR_vec (c x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let r2 := dot3R (fun m => x m - c m) (fun m => x m - c m)
  (-(x i - c i)) / (r2 * Real.sqrt r2)

/-- Second partial `d_i d_j (1 / |x - c|)`. -/
noncomputable def d2InvR_vec (c x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  let r2 := dot3R (fun m => x m - c m) (fun m => x m - c m)
  (3 * (x i - c i) * (x j - c j) - (if i = j then r2 else 0)) / (r2 ^ 2 * Real.sqrt r2)

/-- Off-axis `2`-body Majumdar-Papapetrou harmonic potential `1 + m_1 / |x - c_1| + m_2 / |x - c_2|`. -/
noncomputable def twoBodyPotential3D (m₁ m₂ : ℝ) (c₁ c₂ x : Fin 3 → ℝ) : ℝ :=
  1 + m₁ / rNorm3 (fun i => x i - c₁ i) + m₂ / rNorm3 (fun i => x i - c₂ i)

/-- First partial of `twoBodyPotential3D`. -/
noncomputable def d1TwoBody (m₁ m₂ : ℝ) (c₁ c₂ x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  m₁ * d1InvR_vec c₁ x i + m₂ * d1InvR_vec c₂ x i

/-- Second partial of `twoBodyPotential3D`. -/
noncomputable def d2TwoBody (m₁ m₂ : ℝ) (c₁ c₂ x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  m₁ * d2InvR_vec c₁ x i j + m₂ * d2InvR_vec c₂ x i j

/-- `FCC12` multi-source Green superposition potential `sum_k c_k * green0FCC (x - pts_k)`. -/
noncomputable def phiMultiFCC (m : ℕ) (c : Fin m → ℝ) (pts : Fin m → FCC12) (x : FCC12) : ℝ :=
  ∑ k : Fin m, c k * green0FCC (x - pts k)

/-- `FCC12` vertex electrostatic energy density `(1/4) sum_{e=0}^{11} (d0FCC phi x e)^2`. -/
noncomputable def fccVertexGradEnergy (φ : FCC12 → ℝ) (x : FCC12) : ℝ :=
  (1 / 4 : ℝ) * ∑ e : Fin 12, d0FCC φ x e ^ 2

private lemma gConf3D_mul_inv {N ψ : ℝ} (hN : N ≠ 0) (hψ : ψ ≠ 0) :
    gConf3D N ψ * gConf3DInv N ψ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, gConf3D, gConf3DInv, Matrix.diagonal_apply, Fin.sum_univ_four,
      Matrix.one_apply] <;>
    (simp; try field_simp [hN, hψ])

private lemma sum_univ_four_succ {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ x : Fin 4, f x) = f 0 + f (0 : Fin 3).succ + f (1 : Fin 3).succ + f (2 : Fin 3).succ := by
  rw [Fin.sum_univ_four]; rfl

private lemma sum_univ_four_zero_succ {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ x : Fin 4, f x) = f 0 + ∑ i : Fin 3, f i.succ := by
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  rw [show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl,
      show Fin.succ (1 : Fin 3) = (2 : Fin 4) from rfl,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
  simp only [add_assoc]

private lemma fin4_cases_zero {α : Type*} (z : α) (s : Fin 3 → α) : Fin.cases z s 0 = z := rfl

private lemma fin4_cases_succ {α : Type*} (z : α) (s : Fin 3 → α) (i : Fin 3) :
    Fin.cases z s i.succ = s i := rfl

@[simp] private lemma vec3_uniform (b : ℝ) (i : Fin 3) :
    (![b, b, b] : Fin 3 → ℝ) i = b := by
  fin_cases i <;> rfl

private lemma vec4_uniform_succ (a b : ℝ) (i : Fin 3) :
    (![a, b, b, b] : Fin 4 → ℝ) i.succ = b := by
  fin_cases i <;> rfl

private lemma dgConf3D_hasDerivAt_0 {N ψ : ℝ} (dN dψ : Fin 3 → ℝ) (t : ℝ) (μ ν : Fin 4) :
    HasDerivAt (fun _ : ℝ => gConf3D N ψ μ ν) (dgConf3D N ψ dN dψ 0 μ ν) t := by
  simpa [dgConf3D, fin4_cases_zero] using hasDerivAt_const t (gConf3D N ψ μ ν)

private lemma dgConf3D_hasDerivAt_succ {N_fn ψ_fn : ℝ → ℝ} {dN dψ : Fin 3 → ℝ} {s₀ : ℝ}
    (a : Fin 3) (hN : HasDerivAt N_fn (dN a) s₀) (hψ : HasDerivAt ψ_fn (dψ a) s₀) (μ ν : Fin 4) :
    HasDerivAt (fun s => gConf3D (N_fn s) (ψ_fn s) μ ν)
      (dgConf3D (N_fn s₀) (ψ_fn s₀) dN dψ a.succ μ ν) s₀ := by
  have hN2 : HasDerivAt (fun s => -(N_fn s ^ 2)) (-(2 * N_fn s₀ * dN a)) s₀ := by
    have h := (hN.fun_pow 2).fun_neg
    refine h.congr_deriv ?_
    norm_num
  have hψ4 : HasDerivAt (fun s => ψ_fn s ^ 4) (4 * ψ_fn s₀ ^ 3 * dψ a) s₀ := by
    have h := hψ.fun_pow 4
    refine h.congr_deriv ?_
    norm_num
  rcases fin4_zero_or_succ μ with rfl | ⟨i, rfl⟩ <;>
    rcases fin4_zero_or_succ ν with rfl | ⟨j, rfl⟩
  · simp [gConf3D, dgConf3D]
    simpa [neg_mul] using hN2
  · simp [gConf3D, dgConf3D]
    exact hasDerivAt_const s₀ 0
  · simp [gConf3D, dgConf3D]
    exact hasDerivAt_const s₀ 0
  · by_cases hij : i = j
    · subst hij
      simp only [gConf3D, dgConf3D, Matrix.diagonal_apply, fin4_cases_succ, ↓reduceIte,
        vec4_uniform_succ]
      exact hψ4
    · have hsne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
      simp [gConf3D, dgConf3D, hsne]
      exact hasDerivAt_const s₀ 0

private lemma koszul4_eq_gammaConf3D {N ψ : ℝ} (dN dψ : Fin 3 → ℝ)
    (hN : N ≠ 0) (hψ : ψ ≠ 0) (lam mu nu : Fin 4) :
    koszul4 (gConf3DInv N ψ) (dgConf3D N ψ dN dψ) lam mu nu =
      gammaConf3D N ψ dN dψ lam mu nu := by
  have hgInv_0_0 : gConf3DInv N ψ 0 0 = -(N ^ 2)⁻¹ := by simp [gConf3DInv]
  have hgInv_0_s : ∀ i : Fin 3, gConf3DInv N ψ 0 i.succ = 0 := fun i => by
    simp [gConf3DInv, (Fin.succ_ne_zero i).symm]
  have hgInv_s_0 : ∀ k : Fin 3, gConf3DInv N ψ k.succ 0 = 0 := fun k => by
    simp [gConf3DInv, Fin.succ_ne_zero k]
  have hgInv_s_s : ∀ k r : Fin 3, gConf3DInv N ψ k.succ r.succ =
      if k = r then (ψ ^ 4)⁻¹ else 0 := fun k r => by
    by_cases h : k = r
    · subst h; simp [gConf3DInv]
    · have hs : k.succ ≠ r.succ := fun e => h (Fin.succ_injective _ e)
      simp [gConf3DInv, hs, h]
  have hdg_0 : ∀ a b : Fin 4, dgConf3D N ψ dN dψ 0 a b = 0 := fun _ _ => by
    simp [dgConf3D]
  have hdg_s_00 : ∀ a : Fin 3, dgConf3D N ψ dN dψ a.succ 0 0 = -2 * N * dN a := fun a => by
    simp [dgConf3D]
  have hdg_s_0s : ∀ a b : Fin 3, dgConf3D N ψ dN dψ a.succ 0 b.succ = 0 := fun a b => by
    simp [dgConf3D, (Fin.succ_ne_zero b).symm]
  have hdg_s_s0 : ∀ a b : Fin 3, dgConf3D N ψ dN dψ a.succ b.succ 0 = 0 := fun a b => by
    simp [dgConf3D, Fin.succ_ne_zero b]
  have hdg_s_ss : ∀ a b c : Fin 3, dgConf3D N ψ dN dψ a.succ b.succ c.succ =
      if b = c then 4 * ψ ^ 3 * dψ a else 0 := fun a b c => by
    by_cases h : b = c
    · subst h; simp [dgConf3D]
    · have hs : b.succ ≠ c.succ := fun e => h (Fin.succ_injective _ e)
      simp [dgConf3D, hs, h]
  unfold koszul4
  rcases fin4_zero_or_succ lam with rfl | ⟨k, rfl⟩
  · rw [sum_univ_four_zero_succ]
    have hs0 : (∑ r : Fin 3, gConf3DInv N ψ 0 r.succ *
        (dgConf3D N ψ dN dψ mu nu r.succ + dgConf3D N ψ dN dψ nu mu r.succ -
          dgConf3D N ψ dN dψ r.succ mu nu)) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hgInv_0_s r, zero_mul]
    rw [hs0, add_zero, hgInv_0_0]
    rcases fin4_zero_or_succ mu with rfl | ⟨i, rfl⟩ <;>
      rcases fin4_zero_or_succ nu with rfl | ⟨j, rfl⟩
    · simp [gammaConf3D, hdg_0]
    · simp [gammaConf3D, hdg_0, hdg_s_00]; field_simp [hN]
    · simp [gammaConf3D, hdg_0, hdg_s_00]; field_simp [hN]
    · simp [gammaConf3D, hdg_0, hdg_s_s0]
  · rw [sum_univ_four_zero_succ, hgInv_s_0 k, zero_mul, zero_add]
    have hsumk : (∑ r : Fin 3, gConf3DInv N ψ k.succ r.succ *
        (dgConf3D N ψ dN dψ mu nu r.succ + dgConf3D N ψ dN dψ nu mu r.succ -
          dgConf3D N ψ dN dψ r.succ mu nu)) =
        (ψ ^ 4)⁻¹ * (dgConf3D N ψ dN dψ mu nu k.succ + dgConf3D N ψ dN dψ nu mu k.succ -
          dgConf3D N ψ dN dψ k.succ mu nu) := by
      rw [Finset.sum_eq_single k
        (fun r _ hr => by simp only [hgInv_s_s k r, hr.symm, ↓reduceIte, zero_mul])
        (fun h => (h (Finset.mem_univ k)).elim)]
      simp only [hgInv_s_s k k, ↓reduceIte]
    rw [hsumk]
    rcases fin4_zero_or_succ mu with rfl | ⟨i, rfl⟩ <;>
      rcases fin4_zero_or_succ nu with rfl | ⟨j, rfl⟩
    · simp [gammaConf3D, hdg_0, hdg_s_00]; field_simp [hψ]
    · simp [gammaConf3D, hdg_0, hdg_s_0s]
    · simp [gammaConf3D, hdg_0, hdg_s_0s, hdg_s_s0]
    · simp only [gammaConf3D, fin4_cases_succ, hdg_s_ss, Matrix.of_apply]
      by_cases hjk : j = k
      · subst hjk
        by_cases hik : i = j
        · subst hik; simp; field_simp [hψ]; ring
        · simp [hik]; field_simp [hψ]; ring
      · by_cases hik : i = k
        · subst hik
          have hij : i ≠ j := Ne.symm hjk
          simp [hjk, hij]; field_simp [hψ]; ring
        · by_cases hij : i = j
          · subst hij; simp [hjk]; field_simp [hψ]; ring
          · simp [hjk, hik, hij]

private lemma dgammaConf3D_hasDerivAt_0 {N ψ : ℝ} (dN dψ : Fin 3 → ℝ)
    (ddN ddψ : Fin 3 → Fin 3 → ℝ) (t : ℝ) (lam mu nu : Fin 4) :
    HasDerivAt (fun _ : ℝ => gammaConf3D N ψ dN dψ lam mu nu)
      (dgammaConf3D N ψ dN dψ ddN ddψ 0 lam mu nu) t := by
  simpa [dgammaConf3D, fin4_cases_zero] using hasDerivAt_const t (gammaConf3D N ψ dN dψ lam mu nu)

private lemma dgammaConf3D_hasDerivAt_succ {N_fn ψ_fn : ℝ → ℝ}
    {dN_fn dψ_fn : ℝ → Fin 3 → ℝ} {dN dψ : Fin 3 → ℝ} {ddN ddψ : Fin 3 → Fin 3 → ℝ}
    {s₀ : ℝ} (a : Fin 3)
    (hN0 : N_fn s₀ ≠ 0) (hψ0 : ψ_fn s₀ ≠ 0)
    (hdN0 : dN_fn s₀ = dN) (hdψ0 : dψ_fn s₀ = dψ)
    (hN : HasDerivAt N_fn (dN a) s₀) (hψ : HasDerivAt ψ_fn (dψ a) s₀)
    (hdN : ∀ j : Fin 3, HasDerivAt (fun s => dN_fn s j) (ddN a j) s₀)
    (hdψ : ∀ j : Fin 3, HasDerivAt (fun s => dψ_fn s j) (ddψ a j) s₀)
    (lam mu nu : Fin 4) :
    HasDerivAt (fun s => gammaConf3D (N_fn s) (ψ_fn s) (dN_fn s) (dψ_fn s) lam mu nu)
      (dgammaConf3D (N_fn s₀) (ψ_fn s₀) dN dψ ddN ddψ a.succ lam mu nu) s₀ := by
  have hdN_div : ∀ j : Fin 3,
      HasDerivAt (fun s => dN_fn s j / N_fn s)
        ((N_fn s₀ * ddN a j - dN a * dN j) / N_fn s₀ ^ 2) s₀ := fun j => by
    have hq := (hdN j).fun_div hN hN0
    refine hq.congr_deriv ?_
    rw [hdN0]; field_simp [hN0]
  have hdN_psi4 : ∀ k : Fin 3,
      HasDerivAt (fun s => N_fn s * dN_fn s k / ψ_fn s ^ 4)
        ((dN a * dN k + N_fn s₀ * ddN a k) / ψ_fn s₀ ^ 4 -
          4 * N_fn s₀ * dN k * dψ a / ψ_fn s₀ ^ 5) s₀ := fun k => by
    have hnum := hN.fun_mul (hdN k)
    have hden : HasDerivAt (fun s => ψ_fn s ^ 4) (4 * ψ_fn s₀ ^ 3 * dψ a) s₀ := by
      have h := hψ.fun_pow 4
      refine h.congr_deriv ?_
      norm_num
    have hq := hnum.fun_div hden (pow_ne_zero 4 hψ0)
    refine hq.congr_deriv ?_
    rw [hdN0]; field_simp [hψ0]
  have hspatial : ∀ i j k : Fin 3,
      HasDerivAt (fun s => (2 / ψ_fn s) *
          ((if j = k then dψ_fn s i else 0) +
           (if i = k then dψ_fn s j else 0) -
           (if i = j then dψ_fn s k else 0)))
        ((2 / ψ_fn s₀) *
          ((if j = k then ddψ a i else 0) +
           (if i = k then ddψ a j else 0) -
           (if i = j then ddψ a k else 0)) -
          (2 * dψ a / ψ_fn s₀ ^ 2) *
          ((if j = k then dψ i else 0) +
           (if i = k then dψ j else 0) -
           (if i = j then dψ k else 0))) s₀ := fun i j k => by
    have ht1 : HasDerivAt (fun s => if j = k then dψ_fn s i else 0)
        (if j = k then ddψ a i else 0) s₀ := by
      split_ifs <;> [exact hdψ i; exact hasDerivAt_const s₀ 0]
    have ht2 : HasDerivAt (fun s => if i = k then dψ_fn s j else 0)
        (if i = k then ddψ a j else 0) s₀ := by
      split_ifs <;> [exact hdψ j; exact hasDerivAt_const s₀ 0]
    have ht3 : HasDerivAt (fun s => if i = j then dψ_fn s k else 0)
        (if i = j then ddψ a k else 0) s₀ := by
      split_ifs <;> [exact hdψ k; exact hasDerivAt_const s₀ 0]
    have hinv := (hasDerivAt_const s₀ (2 : ℝ)).fun_div hψ hψ0
    have hq := hinv.fun_mul ((ht1.fun_add ht2).fun_sub ht3)
    refine hq.congr_deriv ?_
    rw [hdψ0]; field_simp [hψ0]; ring
  rcases fin4_zero_or_succ lam with rfl | ⟨k, rfl⟩ <;>
    rcases fin4_zero_or_succ mu with rfl | ⟨i, rfl⟩ <;>
    rcases fin4_zero_or_succ nu with rfl | ⟨j, rfl⟩ <;>
    simp only [gammaConf3D, dgammaConf3D, Matrix.of_apply, fin4_cases_zero, fin4_cases_succ]
  · exact hasDerivAt_const s₀ _
  · exact hdN_div j
  · exact hdN_div i
  · exact hasDerivAt_const s₀ _
  · exact hdN_psi4 k
  · exact hasDerivAt_const s₀ _
  · exact hasDerivAt_const s₀ _
  · exact hspatial i j k

private lemma ricciConf3D_00 (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) (ddN ddψ : Fin 3 → Fin 3 → ℝ)
    (hN : N ≠ 0) (hψ : ψ ≠ 0) :
    ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ) 0 0 =
      N * lap3Sym ddN / ψ ^ 4 + 2 * N * dot3R dN dψ / ψ ^ 5 := by
  unfold ricci4 lap3Sym dot3R
  simp_rw [sum_univ_four_succ]
  simp only [gammaConf3D, dgammaConf3D, Matrix.of_apply, fin4_cases_zero, fin4_cases_succ,
    Fin.sum_univ_three]
  simp
  field_simp [hN, hψ]
  ring

private lemma ricciConf3D_0_succ (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) (ddN ddψ : Fin 3 → Fin 3 → ℝ)
    (_hddN : ∀ i j, ddN i j = ddN j i) (i : Fin 3) :
    ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ) 0 i.succ = 0 := by
  unfold ricci4
  simp_rw [sum_univ_four_succ]
  simp only [gammaConf3D, dgammaConf3D, Matrix.of_apply, fin4_cases_zero, fin4_cases_succ]
  fin_cases i <;> simp

private lemma ricciConf3D_succ_0 (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) (ddN ddψ : Fin 3 → Fin 3 → ℝ)
    (_hN : N ≠ 0) (_hψ : ψ ≠ 0) (i : Fin 3) :
    ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ) i.succ 0 = 0 := by
  unfold ricci4
  simp_rw [sum_univ_four_succ]
  simp only [gammaConf3D, dgammaConf3D, Matrix.of_apply, fin4_cases_zero, fin4_cases_succ]
  fin_cases i <;> simp

private lemma ricciConf3D_ij (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) (ddN ddψ : Fin 3 → Fin 3 → ℝ)
    (hN : N ≠ 0) (hψ : ψ ≠ 0)
    (hddN : ∀ a b, ddN a b = ddN b a) (hddψ : ∀ a b, ddψ a b = ddψ b a)
    (i j : Fin 3) :
    ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ) i.succ j.succ =
      -ddN i j / N +
        (2 / (N * ψ)) * (dN i * dψ j + dN j * dψ i - (if i = j then dot3R dN dψ else 0)) -
        (2 / ψ) * (ddψ i j + (if i = j then lap3Sym ddψ else 0)) +
        (6 / ψ ^ 2) * dψ i * dψ j - (if i = j then (2 / ψ ^ 2) * dot3R dψ dψ else 0) := by
  have hn01 := hddN 0 1; have hn02 := hddN 0 2; have hn12 := hddN 1 2
  have hp01 := hddψ 0 1; have hp02 := hddψ 0 2; have hp12 := hddψ 1 2
  unfold ricci4 lap3Sym dot3R
  simp_rw [sum_univ_four_succ]
  simp only [gammaConf3D, dgammaConf3D, Matrix.of_apply, fin4_cases_zero, fin4_cases_succ,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
  · (try simp)
    field_simp [hN, hψ]
    try simp only [hn01, hn02, hn12, hp01, hp02, hp12]
    ring

private lemma ricciScalarConf3D_eq (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) (ddN ddψ : Fin 3 → Fin 3 → ℝ)
    (hN : N ≠ 0) (hψ : ψ ≠ 0)
    (hddN : ∀ a b, ddN a b = ddN b a) (hddψ : ∀ a b, ddψ a b = ddψ b a) :
    ricciScalar4 (gConf3DInv N ψ)
      (ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ)) =
      -(2 / (N * ψ ^ 4)) * lap3Sym ddN - (4 / (N * ψ ^ 5)) * dot3R dN dψ -
        (8 / ψ ^ 5) * lap3Sym ddψ := by
  have h00 := ricciConf3D_00 N ψ dN dψ ddN ddψ hN hψ
  have hij := ricciConf3D_ij N ψ dN dψ ddN ddψ hN hψ hddN hddψ
  unfold ricciScalar4
  have hrow : ∀ μ : Fin 4,
      (∑ ν : Fin 4, gConf3DInv N ψ μ ν *
        ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ) μ ν) =
      gConf3DInv N ψ μ μ *
        ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ) μ μ := fun μ => by
    fin_cases μ <;> simp [Fin.sum_univ_four, gConf3DInv]
  have hg0 : gConf3DInv N ψ 0 0 = -(N ^ 2)⁻¹ := by simp [gConf3DInv]
  have hg1 : gConf3DInv N ψ (0 : Fin 3).succ (0 : Fin 3).succ = (ψ ^ 4)⁻¹ := by simp [gConf3DInv]
  have hg2 : gConf3DInv N ψ (1 : Fin 3).succ (1 : Fin 3).succ = (ψ ^ 4)⁻¹ := by simp [gConf3DInv]
  have hg3 : gConf3DInv N ψ (2 : Fin 3).succ (2 : Fin 3).succ = (ψ ^ 4)⁻¹ := by simp [gConf3DInv]
  rw [sum_univ_four_succ, hrow 0, hrow (0 : Fin 3).succ, hrow (1 : Fin 3).succ, hrow (2 : Fin 3).succ,
    hg0, hg1, hg2, hg3, h00, hij 0 0, hij 1 1, hij 2 2]
  unfold lap3Sym dot3R
  simp only [↓reduceIte, Fin.sum_univ_three]
  field_simp [hN, hψ]
  ring

private lemma einsteinConf3D_constraints (N ψ : ℝ) (dN dψ : Fin 3 → ℝ)
    (ddN ddψ : Fin 3 → Fin 3 → ℝ) (hN : N ≠ 0) (hψ : ψ ≠ 0)
    (hddN : ∀ a b, ddN a b = ddN b a) (hddψ : ∀ a b, ddψ a b = ddψ b a) :
    (∀ i : Fin 3,
      einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
        (dgammaConf3D N ψ dN dψ ddN ddψ) 0 i.succ = 0 ∧
      einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
        (dgammaConf3D N ψ dN dψ ddN ddψ) i.succ 0 = 0) ∧
    einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
      (dgammaConf3D N ψ dN dψ ddN ddψ) 0 0 = -4 * N ^ 2 / ψ ^ 5 * lap3Sym ddψ := by
  have hsc := ricciScalarConf3D_eq N ψ dN dψ ddN ddψ hN hψ hddN hddψ
  refine ⟨fun i => ?_, ?_⟩
  · have hg0i : gConf3D N ψ 0 i.succ = 0 := by fin_cases i <;> simp [gConf3D]
    have hgi0 : gConf3D N ψ i.succ 0 = 0 := by fin_cases i <;> simp [gConf3D]
    refine ⟨?_, ?_⟩
    · simp only [einstein4, hg0i, ricciConf3D_0_succ N ψ dN dψ ddN ddψ hddN i]; ring
    · simp only [einstein4, hgi0, ricciConf3D_succ_0 N ψ dN dψ ddN ddψ hN hψ i]; ring
  · have hg00 : gConf3D N ψ 0 0 = -(N ^ 2) := by simp [gConf3D]
    have h00 := ricciConf3D_00 N ψ dN dψ ddN ddψ hN hψ
    simp only [einstein4, hg00, h00, hsc]
    field_simp [hN, hψ]
    ring

private lemma mp_chain_hasDerivAt {U_fn : ℝ → ℝ} {dU_fn : ℝ → Fin 3 → ℝ}
    {dU : Fin 3 → ℝ} {ddU : Fin 3 → Fin 3 → ℝ} {s₀ : ℝ} (a : Fin 3)
    (hU_pos : 0 < U_fn s₀) (hdU0 : dU_fn s₀ = dU)
    (hU : HasDerivAt U_fn (dU a) s₀)
    (hdU : ∀ j : Fin 3, HasDerivAt (fun s => dU_fn s j) (ddU a j) s₀) :
    HasDerivAt (fun s => (U_fn s)⁻¹) (dN_MP (U_fn s₀) dU a) s₀ ∧
    HasDerivAt (fun s => Real.sqrt (U_fn s)) (dpsi_MP (U_fn s₀) dU a) s₀ ∧
    (∀ j : Fin 3, HasDerivAt (fun s => dN_MP (U_fn s) (dU_fn s) j)
      (ddN_MP (U_fn s₀) dU ddU a j) s₀) ∧
    (∀ j : Fin 3, HasDerivAt (fun s => dpsi_MP (U_fn s) (dU_fn s) j)
      (ddpsi_MP (U_fn s₀) dU ddU a j) s₀) := by
  have hU_ne : U_fn s₀ ≠ 0 := hU_pos.ne'
  have hsq_pos : 0 < Real.sqrt (U_fn s₀) := Real.sqrt_pos.mpr hU_pos
  have hsq_ne : Real.sqrt (U_fn s₀) ≠ 0 := hsq_pos.ne'
  have hsq2 : Real.sqrt (U_fn s₀) ^ 2 = U_fn s₀ := Real.sq_sqrt hU_pos.le
  have hN1 : HasDerivAt (fun s => (U_fn s)⁻¹) (dN_MP (U_fn s₀) dU a) s₀ := by
    have h := hU.inv hU_ne
    refine h.congr_deriv ?_
    unfold dN_MP; ring
  have hpsi1 : HasDerivAt (fun s => Real.sqrt (U_fn s)) (dpsi_MP (U_fn s₀) dU a) s₀ := by
    have h := hU.sqrt hU_ne
    refine h.congr_deriv ?_
    unfold dpsi_MP; ring
  have hN2 : ∀ j : Fin 3, HasDerivAt (fun s => dN_MP (U_fn s) (dU_fn s) j)
      (ddN_MP (U_fn s₀) dU ddU a j) s₀ := fun j => by
    have hnum := (hdU j).fun_neg
    have hden : HasDerivAt (fun s => U_fn s ^ 2) (2 * U_fn s₀ * dU a) s₀ := by
      have h := hU.fun_pow 2
      refine h.congr_deriv ?_
      norm_num
    have hq := hnum.fun_div hden (pow_ne_zero 2 hU_ne)
    refine hq.congr_deriv ?_
    rw [hdU0]; unfold ddN_MP; field_simp [hU_ne]; ring
  have hpsi2 : ∀ j : Fin 3, HasDerivAt (fun s => dpsi_MP (U_fn s) (dU_fn s) j)
      (ddpsi_MP (U_fn s₀) dU ddU a j) s₀ := fun j => by
    have hsq := hU.sqrt hU_ne
    have hden := hsq.const_mul 2
    have hq := (hdU j).fun_div hden (mul_ne_zero (by norm_num) hsq_ne)
    refine hq.congr_deriv ?_
    rw [hdU0]; unfold ddpsi_MP
    field_simp [hU_ne, hsq_ne]
    rw [show Real.sqrt (U_fn s₀) ^ 2 = U_fn s₀ from hsq2]
    ring
  exact ⟨hN1, hpsi1, hN2, hpsi2⟩

private lemma maxwellTEM4_elec3D_00 (N ψ : ℝ) (dφ : Fin 3 → ℝ) (hN : N ≠ 0) (hψ : ψ ≠ 0) :
    maxwellTEM4 (gConf3D N ψ) (gConf3DInv N ψ) (F_elec3D dφ) 0 0 =
      (1 / (8 * Real.pi)) * dot3R dφ dφ / ψ ^ 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [maxwellTEM4, gConf3D, gConf3DInv, F_elec3D, dot3R, Fin.sum_univ_four,
    Fin.sum_univ_three, Matrix.diagonal_apply]
  simp
  field_simp [hN, hψ, hpi]; ring

private lemma mp_einstein_eq_maxwell {U : ℝ} (dU : Fin 3 → ℝ) (ddU : Fin 3 → Fin 3 → ℝ)
    (hU : 0 < U) (hddU : ∀ a b, ddU a b = ddU b a) (hlap : lap3Sym ddU = 0) :
    let N := U⁻¹
    let ψ := Real.sqrt U
    let dN := dN_MP U dU
    let ddN := ddN_MP U dU ddU
    let dψ := dpsi_MP U dU
    let ddψ := ddpsi_MP U dU ddU
    let dφ := dN_MP U dU
    (∀ μ ν : Fin 4,
      einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
        (dgammaConf3D N ψ dN dψ ddN ddψ) μ ν =
      8 * Real.pi * maxwellTEM4 (gConf3D N ψ) (gConf3DInv N ψ) (F_elec3D dφ) μ ν) ∧
    ricciScalar4 (gConf3DInv N ψ)
      (ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ)) = 0 := by
  intro N ψ dN ddN dψ ddψ dφ
  have hU0 : U ≠ 0 := hU.ne'
  have hN0 : N ≠ 0 := inv_ne_zero hU0
  have hψ_pos : 0 < ψ := Real.sqrt_pos.mpr hU
  have hψ0 : ψ ≠ 0 := hψ_pos.ne'
  have hψ2 : ψ ^ 2 = U := Real.sq_sqrt hU.le
  have hψ4 : ψ ^ 4 = U ^ 2 := by rw [show ψ ^ 4 = (ψ ^ 2) ^ 2 by ring, hψ2]
  have hp6 : ψ ^ 6 = U ^ 3 := by rw [show ψ ^ 6 = (ψ ^ 2) ^ 3 by ring, hψ2]
  have hp8 : ψ ^ 8 = U ^ 4 := by rw [show ψ ^ 8 = (ψ ^ 2) ^ 4 by ring, hψ2]
  have hddN_sym : ∀ a b, ddN a b = ddN b a := fun a b => by
    dsimp only [ddN, ddN_MP]; rw [hddU a b]; ring
  have hddψ_sym : ∀ a b, ddψ a b = ddψ b a := fun a b => by
    dsimp only [ddψ, ddpsi_MP]; rw [hddU a b]; ring
  have hlapN : lap3Sym ddN = 2 * dot3R dU dU / U ^ 3 := by
    dsimp only [lap3Sym, ddN, ddN_MP, dot3R]
    have hsum : ddU 0 0 + ddU 1 1 + ddU 2 2 = 0 := hlap
    rw [Fin.sum_univ_three]
    linear_combination (-1 / U ^ 2) * hsum
  have hdotNψ : dot3R dN dψ = -(dot3R dU dU / (2 * U ^ 2 * ψ)) := by
    dsimp only [dot3R, dN, dN_MP, dψ, dpsi_MP]
    simp only [Fin.sum_univ_three]
    field_simp [hU0, hψ0]; ring
  have hlapψ : lap3Sym ddψ = -(dot3R dU dU / (4 * U * ψ)) := by
    dsimp only [lap3Sym, ddψ, ddpsi_MP, dot3R]
    have hsum : ddU 0 0 + ddU 1 1 + ddU 2 2 = 0 := hlap
    rw [Fin.sum_univ_three]
    have hlhs : ddU 0 0 / (2 * ψ) - dU 0 * dU 0 / (4 * U * ψ) +
        (ddU 1 1 / (2 * ψ) - dU 1 * dU 1 / (4 * U * ψ)) +
        (ddU 2 2 / (2 * ψ) - dU 2 * dU 2 / (4 * U * ψ)) =
        (ddU 0 0 + ddU 1 1 + ddU 2 2) / (2 * ψ) -
          (dU 0 * dU 0 + dU 1 * dU 1 + dU 2 * dU 2) / (4 * U * ψ) := by ring
    rw [hlhs, hsum, zero_div, zero_sub]
  have hR0 : ricciScalar4 (gConf3DInv N ψ)
      (ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ)) = 0 := by
    rw [ricciScalarConf3D_eq N ψ dN dψ ddN ddψ hN0 hψ0 hddN_sym hddψ_sym, hlapN, hdotNψ, hlapψ]
    dsimp only [N]
    rw [show U = ψ ^ 2 from hψ2.symm]
    field_simp [hψ0]
    ring
  have hcons := einsteinConf3D_constraints N ψ dN dψ ddN ddψ hN0 hψ0 hddN_sym hddψ_sym
  have hij := ricciConf3D_ij N ψ dN dψ ddN ddψ hN0 hψ0 hddN_sym hddψ_sym
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hT_spatial : ∀ i j : Fin 3,
      maxwellTEM4 (gConf3D N ψ) (gConf3DInv N ψ) (F_elec3D dφ) i.succ j.succ =
        (1 / (4 * Real.pi)) *
          (-(dφ i * dφ j / N ^ 2) +
            (if i = j then (1 / 2 : ℝ) * dot3R dφ dφ / N ^ 2 else 0)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [maxwellTEM4, gConf3D, gConf3DInv, F_elec3D, dot3R, Fin.sum_univ_four,
        Fin.sum_univ_three]
    all_goals field_simp [hN0, hψ0, hpi]
    all_goals ring
  refine ⟨fun μ ν => ?_, hR0⟩
  rcases fin4_zero_or_succ μ with rfl | ⟨i, rfl⟩ <;>
    rcases fin4_zero_or_succ ν with rfl | ⟨j, rfl⟩
  · rw [hcons.2, maxwellTEM4_elec3D_00 N ψ dφ hN0 hψ0, hlapψ]
    dsimp only [N, dφ, dN_MP, dot3R]
    simp only [Fin.sum_univ_three]
    rw [show U = ψ ^ 2 from hψ2.symm]
    field_simp [hψ0, hpi]
  · rw [(hcons.1 j).1]
    fin_cases j <;> simp [maxwellTEM4, gConf3D, gConf3DInv, F_elec3D, Fin.sum_univ_four]
  · rw [(hcons.1 i).2]
    fin_cases i <;> simp [maxwellTEM4, gConf3D, gConf3DInv, F_elec3D, Fin.sum_univ_four]
  · simp only [einstein4, hij i j, hR0, mul_zero, sub_zero, hT_spatial i j]
    have hdotN : dot3R dN dψ = -(dot3R dU dU / (2 * U ^ 2 * ψ)) := hdotNψ
    have hdotψ : dot3R dψ dψ = dot3R dU dU / (4 * U) := by
      dsimp only [dot3R, dψ, dpsi_MP]
      simp only [Fin.sum_univ_three]
      field_simp [hψ0]
      rw [hψ2]; ring
    have hdotφ : dot3R dφ dφ = dot3R dU dU / U ^ 4 := by
      dsimp only [dot3R, dφ, dN_MP]
      simp only [Fin.sum_univ_three]
      field_simp [hU0]
    rw [hdotN, hdotψ, hlapψ, hdotφ]
    by_cases heq : i = j
    · subst heq
      simp only [↓reduceIte]
      dsimp only [N, ddN, dN, ddψ, dψ, dφ, ddN_MP, dN_MP, ddpsi_MP, dpsi_MP, dot3R]
      simp only [Fin.sum_univ_three]
      rw [show Real.sqrt U = ψ from rfl, show U = ψ ^ 2 from hψ2.symm]
      field_simp [hψ0, hpi]
      ring
    · simp only [heq, ↓reduceIte, sub_zero, add_zero]
      dsimp only [N, ddN, dN, ddψ, dψ, dφ, ddN_MP, dN_MP, ddpsi_MP, dpsi_MP]
      rw [show Real.sqrt U = ψ from rfl, show U = ψ ^ 2 from hψ2.symm]
      field_simp [hψ0, hpi]
      ring

private lemma invR_vec_derivs (c x : Fin 3 → ℝ) (hxc : x ≠ c) (a : Fin 3) :
    HasDerivAt (fun s => 1 / rNorm3 (fun i => update3 x a s i - c i)) (d1InvR_vec c x a) (x a) ∧
    (∀ b : Fin 3, HasDerivAt (fun s => d1InvR_vec c (update3 x a s) b) (d2InvR_vec c x a b) (x a)) ∧
    (∀ b : Fin 3, d2InvR_vec c x a b = d2InvR_vec c x b a) ∧
    lap3Sym (d2InvR_vec c x) = 0 := by
  have hne : (fun i => x i - c i) ≠ 0 := by
    intro h0; apply hxc; ext i; exact sub_eq_zero.mp (congrFun h0 i)
  have hr2_pos : 0 < dot3R (fun i => x i - c i) (fun i => x i - c i) := dot3R_self_pos_of_ne hne
  have hr_pos : 0 < Real.sqrt (dot3R (fun i => x i - c i) (fun i => x i - c i)) :=
    Real.sqrt_pos.mpr hr2_pos
  have hr2_ne : dot3R (fun i => x i - c i) (fun i => x i - c i) ≠ 0 := hr2_pos.ne'
  have hr_ne : Real.sqrt (dot3R (fun i => x i - c i) (fun i => x i - c i)) ≠ 0 := hr_pos.ne'
  have hsq : Real.sqrt (dot3R (fun i => x i - c i) (fun i => x i - c i)) ^ 2 =
      dot3R (fun i => x i - c i) (fun i => x i - c i) := Real.sq_sqrt hr2_pos.le
  let q : ℝ → ℝ := fun s => dot3R (fun i => update3 x a s i - c i) (fun i => update3 x a s i - c i)
  have hq0 : q (x a) = dot3R (fun i => x i - c i) (fun i => x i - c i) := by
    dsimp only [q]; rw [update3_eq_self]
  have hlin : ∀ i : Fin 3, HasDerivAt (fun s => update3 x a s i - c i)
      (if i = a then (1 : ℝ) else 0) (x a) := fun i => by
    by_cases hi : i = a
    · subst hi; simpa [update3] using (hasDerivAt_id' (x i)).sub_const (c i)
    · simpa [update3, hi] using hasDerivAt_const (x a) (x i - c i)
  have hq : HasDerivAt q (2 * (x a - c a)) (x a) := by
    have hd := hasDerivAt_dot3R hlin hlin
    refine hd.congr_deriv ?_
    rw [update3_eq_self]
    unfold dot3R
    fin_cases a <;> simp <;> ring
  have hsqrt : HasDerivAt (fun s => Real.sqrt (q s))
      ((x a - c a) / Real.sqrt (q (x a))) (x a) := by
    have hs := hq.sqrt (by rw [hq0]; exact hr2_ne)
    refine hs.congr_deriv ?_
    rw [hq0]
    field_simp [hr_ne]
  have h1 : HasDerivAt (fun s => 1 / rNorm3 (fun i => update3 x a s i - c i))
      (d1InvR_vec c x a) (x a) := by
    have hdiv := (hasDerivAt_const (x a) (1 : ℝ)).fun_div hsqrt (by rw [hq0]; exact hr_ne)
    refine hdiv.congr_deriv ?_
    dsimp only [d1InvR_vec]
    rw [hq0, hsq]
    field_simp [hr2_ne, hr_ne]; ring
  have h2 : ∀ b : Fin 3,
      HasDerivAt (fun s => d1InvR_vec c (update3 x a s) b) (d2InvR_vec c x a b) (x a) := fun b => by
    have hnum := (hlin b).fun_neg
    have hden := hq.fun_mul hsqrt
    have hden0 : q (x a) * Real.sqrt (q (x a)) ≠ 0 := by
      rw [hq0]; exact mul_ne_zero hr2_ne hr_ne
    have hdiv := hnum.fun_div hden hden0
    refine hdiv.congr_deriv ?_
    dsimp only [d2InvR_vec]
    rw [hq0, update3_eq_self]
    set rn := Real.sqrt (dot3R (fun i => x i - c i) (fun i => x i - c i))
    have hsq_rn : dot3R (fun i => x i - c i) (fun i => x i - c i) = rn ^ 2 := hsq.symm
    have hrn_ne : rn ≠ 0 := hr_ne
    rw [hsq_rn]
    by_cases hab : b = a
    · subst hab
      simp only [↓reduceIte]
      field_simp [hrn_ne]
      ring
    · have hab' : a ≠ b := Ne.symm hab
      simp only [hab, hab', ↓reduceIte]
      field_simp [hrn_ne]
      ring
  have hsymm : ∀ b : Fin 3, d2InvR_vec c x a b = d2InvR_vec c x b a := fun b => by
    dsimp only [d2InvR_vec]
    by_cases h : a = b
    · subst h; rfl
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']; ring
  have hlap : lap3Sym (d2InvR_vec c x) = 0 := by
    dsimp only [lap3Sym, d2InvR_vec]
    simp only [↓reduceIte]
    unfold dot3R
    rw [Fin.sum_univ_three]
    field_simp [hr2_ne, hr_ne]; ring
  exact ⟨h1, h2, hsymm, hlap⟩

private lemma fcc12_multi_superposition_and_green (m : ℕ) (c : Fin m → ℝ) (pts : Fin m → FCC12) :
    (∑ x : FCC12, phiMultiFCC m c pts x = 0) ∧
    (∀ x : FCC12, -lapFCC (phiMultiFCC m c pts) x =
      12 * ((∑ k : Fin m, if x = pts k then c k else 0) - (∑ k : Fin m, c k) / 864)) ∧
    (∀ φ : FCC12 → ℝ,
      ∑ x : FCC12, φ x * (-lapFCC φ x) = (1 / 2 : ℝ) * ∑ x : FCC12, ∑ e : Fin 12, d0FCC φ x e ^ 2 ∧
      ∑ x : FCC12, φ x * (-lapFCC φ x) = 2 * ∑ x : FCC12, fccVertexGradEnergy φ x ∧
      0 ≤ ∑ x : FCC12, φ x * (-lapFCC φ x)) ∧
    (∀ E : Fin 3 → ℝ,
      (1 / 4 : ℝ) * ∑ e : Fin 12, (∑ i : Fin 3, (fccShiftsZ e i : ℝ) * E i) ^ 2 = 2 * dot3R E E) := by
  have hN := FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1
  have hC := CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.1
  have hK := KKProtonStabilitySpin8PeriodicityAndBianchi.CommutingOperator_LinearizedEinstein_Bianchi_And_E12_l1_Weights.2.2.1.2.2.2.2.1
  have hsum_zero : ∑ x : FCC12, phiMultiFCC m c pts x = 0 := by
    unfold phiMultiFCC
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    have hshift : (∑ x : FCC12, green0FCC (x - pts k)) = ∑ x : FCC12, green0FCC x :=
      Fintype.sum_equiv (Equiv.subRight (pts k)) (fun x => green0FCC (x - pts k)) green0FCC
        (fun _ => rfl)
    rw [hshift, hN.2.1, mul_zero]
  have hlap_eq : ∀ x : FCC12, -lapFCC (phiMultiFCC m c pts) x =
      12 * ((∑ k : Fin m, if x = pts k then c k else 0) - (∑ k : Fin m, c k) / 864) := by
    intro x
    have hlin : lapFCC (phiMultiFCC m c pts) x =
        ∑ k : Fin m, c k * lapFCC (fun y => green0FCC (y - pts k)) x := by
      unfold phiMultiFCC lapFCC divFCC d0FCC
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    have htrans : ∀ k : Fin m,
        lapFCC (fun y => green0FCC (y - pts k)) x = lapFCC green0FCC (x - pts k) := fun k => by
      unfold lapFCC divFCC d0FCC
      dsimp only
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [show x + fccShiftVec e - pts k = x - pts k + fccShiftVec e by abel]
    have hgreen_x : ∀ y : FCC12, -lapFCC green0FCC y =
        12 * ((if y = 0 then (1 : ℝ) else 0) - (1 / 864 : ℝ)) := fun y => by
      by_cases hy : y = 0
      · subst hy; simp only [↓reduceIte]; have := hN.2.2.1; linarith
      · have := hN.2.2.2.1 y hy; simp only [hy, ↓reduceIte]; linarith
    rw [hlin, ← Finset.sum_neg_distrib]
    have hterm : ∀ k : Fin m, -(c k * lapFCC (fun y => green0FCC (y - pts k)) x) =
        12 * ((if x = pts k then c k else 0) - c k / 864) := fun k => by
      rw [htrans k, show -(c k * lapFCC green0FCC (x - pts k)) =
        c k * (-lapFCC green0FCC (x - pts k)) by ring, hgreen_x (x - pts k)]
      by_cases hx : x = pts k
      · subst hx; simp; ring
      · have hne : x - pts k ≠ 0 := sub_ne_zero.mpr hx
        simp [hx, hne]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hgreen_id : ∀ φ : FCC12 → ℝ,
      ∑ x : FCC12, φ x * (-lapFCC φ x) = (1 / 2 : ℝ) * ∑ x : FCC12, ∑ e : Fin 12, d0FCC φ x e ^ 2 ∧
      ∑ x : FCC12, φ x * (-lapFCC φ x) = 2 * ∑ x : FCC12, fccVertexGradEnergy φ x ∧
      0 ≤ ∑ x : FCC12, φ x * (-lapFCC φ x) := fun φ => by
    have hg := hC.1 φ φ
    have hsq : edgeInner (d0FCC φ) (d0FCC φ) = ∑ x : FCC12, ∑ e : Fin 12, d0FCC φ x e ^ 2 := by
      unfold edgeInner
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => (sq _).symm
    have he1 : ∑ x : FCC12, φ x * (-lapFCC φ x) =
        (1 / 2 : ℝ) * ∑ x : FCC12, ∑ e : Fin 12, d0FCC φ x e ^ 2 := by
      rw [hg, hsq]
    have he2 : ∑ x : FCC12, φ x * (-lapFCC φ x) = 2 * ∑ x : FCC12, fccVertexGradEnergy φ x := by
      rw [he1]; unfold fccVertexGradEnergy; rw [← Finset.mul_sum]; ring
    exact ⟨he1, he2, hC.2.1 φ⟩
  have hlin_E : ∀ E : Fin 3 → ℝ,
      (1 / 4 : ℝ) * ∑ e : Fin 12, (∑ i : Fin 3, (fccShiftsZ e i : ℝ) * E i) ^ 2 = 2 * dot3R E E := by
    intro E
    have hgram : ∀ i j : Fin 3,
        (∑ e : Fin 12, (fccShiftsZ e i : ℝ) * (fccShiftsZ e j : ℝ)) = if i = j then 8 else 0 := by
      intro i j
      have hg := hK i j
      have hcast : (∑ e : Fin 12, ((fccShiftsZ e i * fccShiftsZ e j : ℤ) : ℝ)) =
          ((if i = j then (8 : ℤ) else 0 : ℤ) : ℝ) := by
        rw [← Int.cast_sum, hg]
      simpa [Int.cast_mul] using hcast
    have hexp : (∑ e : Fin 12, (∑ i : Fin 3, (fccShiftsZ e i : ℝ) * E i) ^ 2) =
        8 * dot3R E E := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : (∑ i : Fin 3, ∑ e : Fin 12, ∑ j : Fin 3,
            (fccShiftsZ e i : ℝ) * E i * ((fccShiftsZ e j : ℝ) * E j)) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (∑ e : Fin 12, (fccShiftsZ e i : ℝ) * (fccShiftsZ e j : ℝ)) * (E i * E j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [h1]
      simp_rw [hgram]
      unfold dot3R
      simp [Fin.sum_univ_three]
      ring
    rw [hexp]; ring
  exact ⟨hsum_zero, hlap_eq, hgreen_id, hlin_E⟩


/-! ## §2. First-Order Einstein Equations: Exact `HasDerivAt` Linearization & Harmonic Gauge (`CRY-070`) -/

/-- First-order perturbed metric `g_eps = eta4 + eps * h`. -/
noncomputable def gPertEps (h : Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  SpecialRelativity.eta4 + ε • h

/-- `O(eps)` perturbed inverse metric `gInv_eps = eta4 - eps * (eta4 * h * eta4)`. -/
noncomputable def gInvPertEps (h : Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  SpecialRelativity.eta4 - ε • (SpecialRelativity.eta4 * h * SpecialRelativity.eta4)

/-- First-order metric coordinate partials `dg_eps = eps * dh`. -/
noncomputable def dgPertEps (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun α => ε • dh α

/-- Nonlinear Koszul Christoffel symbols evaluated on `g_eps`. -/
noncomputable def gammaPertEps (h : Matrix (Fin 4) (Fin 4) ℝ)
    (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  koszul4 (gInvPertEps h ε) (dgPertEps dh ε)

/-- Exact spacetime coordinate derivative `d_alpha (gammaPertEps)` via product rule on `koszul4`. -/
noncomputable def dgammaPertEps (h : Matrix (Fin 4) (Fin 4) ℝ)
    (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (ε : ℝ) (α lam mu nu : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ rho : Fin 4,
    (-(ε • (SpecialRelativity.eta4 * dh α * SpecialRelativity.eta4)) lam rho *
        (dgPertEps dh ε mu nu rho + dgPertEps dh ε nu mu rho - dgPertEps dh ε rho mu nu) +
      gInvPertEps h ε lam rho *
        (ε • d2h α mu nu rho + ε • d2h α nu mu rho - ε • d2h α rho mu nu))

/-- Linearized Christoffel tensor `Gamma^{(1)lam}_{mu nu}`. -/
noncomputable def gammaLin1 (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (lam mu nu : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ rho : Fin 4, SpecialRelativity.eta4 lam rho * (dh mu nu rho + dh nu mu rho - dh rho mu nu)

/-- Linearized Christoffel partial derivative `d_alpha Gamma^{(1)lam}_{mu nu}`. -/
noncomputable def dgammaLin1 (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (α lam mu nu : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ rho : Fin 4,
    SpecialRelativity.eta4 lam rho * (d2h α mu nu rho + d2h α nu mu rho - d2h α rho mu nu)

/-- Linearized Ricci tensor `R^{(1)}_{mu nu}`. -/
noncomputable def ricciLin1 (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) : ℝ :=
  ∑ lam : Fin 4, (dgammaLin1 d2h lam lam mu nu - dgammaLin1 d2h nu lam mu lam)

/-- Linearized Ricci scalar `R^{(1)}`. -/
noncomputable def ricciScalarLin1 (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, SpecialRelativity.eta4 a b * ricciLin1 d2h a b

/-- Linearized Einstein tensor `G^{(1)}_{mu nu}`. -/
noncomputable def einsteinLin1 (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (mu nu : Fin 4) : ℝ :=
  ricciLin1 d2h mu nu - (1 / 2 : ℝ) * SpecialRelativity.eta4 mu nu * ricciScalarLin1 d2h

/-- Concrete `4D` symmetric `2`-jet space `(val, grad, hess)` bridging `HasDerivAt` linearization
to Gem #7's universal commuting-operator `einsteinOp`. -/
@[ext]
structure Jet2Sym4 where
  val : ℝ
  grad : Fin 4 → ℝ
  hess : Matrix (Fin 4) (Fin 4) ℝ
  hess_symm : ∀ a b : Fin 4, hess a b = hess b a

instance : Zero Jet2Sym4 where
  zero := ⟨0, 0, 0, fun _ _ => rfl⟩

instance : Add Jet2Sym4 where
  add x y := ⟨x.val + y.val, x.grad + y.grad, x.hess + y.hess,
    fun a b => by simp [x.hess_symm a b, y.hess_symm a b]⟩

instance : Neg Jet2Sym4 where
  neg x := ⟨-x.val, -x.grad, -x.hess, fun a b => by simp [x.hess_symm a b]⟩

instance : Sub Jet2Sym4 where
  sub x y := ⟨x.val - y.val, x.grad - y.grad, x.hess - y.hess,
    fun a b => by simp [x.hess_symm a b, y.hess_symm a b]⟩

instance : SMul ℝ Jet2Sym4 where
  smul c x := ⟨c * x.val, c • x.grad, c • x.hess,
    fun a b => by simp [x.hess_symm a b]⟩

@[simp] private lemma jet2_zero_val : (0 : Jet2Sym4).val = 0 := rfl
@[simp] private lemma jet2_zero_grad : (0 : Jet2Sym4).grad = 0 := rfl
@[simp] private lemma jet2_zero_hess : (0 : Jet2Sym4).hess = 0 := rfl
@[simp] private lemma jet2_add_val (x y : Jet2Sym4) : (x + y).val = x.val + y.val := rfl
@[simp] private lemma jet2_add_grad (x y : Jet2Sym4) : (x + y).grad = x.grad + y.grad := rfl
@[simp] private lemma jet2_add_hess (x y : Jet2Sym4) : (x + y).hess = x.hess + y.hess := rfl
@[simp] private lemma jet2_neg_val (x : Jet2Sym4) : (-x).val = -x.val := rfl
@[simp] private lemma jet2_neg_grad (x : Jet2Sym4) : (-x).grad = -x.grad := rfl
@[simp] private lemma jet2_neg_hess (x : Jet2Sym4) : (-x).hess = -x.hess := rfl
@[simp] private lemma jet2_sub_val (x y : Jet2Sym4) : (x - y).val = x.val - y.val := rfl
@[simp] private lemma jet2_sub_grad (x y : Jet2Sym4) : (x - y).grad = x.grad - y.grad := rfl
@[simp] private lemma jet2_sub_hess (x y : Jet2Sym4) : (x - y).hess = x.hess - y.hess := rfl
@[simp] private lemma jet2_smul_val (c : ℝ) (x : Jet2Sym4) : (c • x).val = c * x.val := rfl
@[simp] private lemma jet2_smul_grad (c : ℝ) (x : Jet2Sym4) : (c • x).grad = c • x.grad := rfl
@[simp] private lemma jet2_smul_hess (c : ℝ) (x : Jet2Sym4) : (c • x).hess = c • x.hess := rfl
instance : AddCommGroup Jet2Sym4 where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

@[simp] private lemma jet2_sum_val {ι : Type*} (s : Finset ι) (f : ι → Jet2Sym4) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

instance : Module ℝ Jet2Sym4 where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Commuting `ℝ`-linear jet shift operator `d_alpha` on `Jet2Sym4`. -/
def shiftJet2 (α : Fin 4) : Jet2Sym4 →ₗ[ℝ] Jet2Sym4 where
  toFun j := ⟨j.grad α, fun β => j.hess α β, 0, fun _ _ => rfl⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- Embed `(h, dh, d2h)` at a point into `Matrix (Fin 4) (Fin 4) Jet2Sym4`. -/
def jetOfPert (h : Matrix (Fin 4) (Fin 4) ℝ)
    (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hd2_sym : ∀ α β μ ν, d2h α β μ ν = d2h β α μ ν) :
    Matrix (Fin 4) (Fin 4) Jet2Sym4 :=
  Matrix.of fun μ ν =>
    ⟨h μ ν, fun α => dh α μ ν, Matrix.of fun α β => d2h α β μ ν,
      fun a b => hd2_sym a b μ ν⟩

/-- Second derivatives of the trace-reversed perturbation `hbar_{mu nu}`. -/
noncomputable def d2hbar (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (α β μ ν : Fin 4) : ℝ :=
  d2h α β μ ν - (1 / 2 : ℝ) * SpecialRelativity.eta4 μ ν *
    ∑ c : Fin 4, SpecialRelativity.eta4 c c * d2h α β c c

/-- Static pressureless source stress-energy `diag(rho, 0, 0, 0)`. -/
def T_dustStatic (ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![ρ, 0, 0, 0]

/-- `O(w)` moving-source stress tensor `(T_{00} = rho, T_{0i} = T_{i0} = -rho w_i, T_{ij} = 0)`. -/
def T_movingO1 (ρ : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ρ, -(ρ * w 0), -(ρ * w 1), -(ρ * w 2);
     -(ρ * w 0), 0, 0, 0;
     -(ρ * w 1), 0, 0, 0;
     -(ρ * w 2), 0, 0, 0]

/-- `O(w)` boosted static potential `hbar` (`hbar_{00} = 4 U, hbar_{0i} = -4 U w_i`). -/
noncomputable def hbarMovingO1 (U : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![4 * U, -(4 * U * w 0), -(4 * U * w 1), -(4 * U * w 2);
     -(4 * U * w 0), 0, 0, 0;
     -(4 * U * w 1), 0, 0, 0;
     -(4 * U * w 2), 0, 0, 0]

private lemma eta4_mul_eta4 : SpecialRelativity.eta4 * SpecialRelativity.eta4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [SpecialRelativity.eta4]

private lemma gPertEps_mul_inv_hasDerivAt (h : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    (∀ ε : ℝ, (gPertEps h ε * gInvPertEps h ε) μ ν =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν -
        ε ^ 2 * (h * SpecialRelativity.eta4 * h * SpecialRelativity.eta4) μ ν) ∧
    HasDerivAt (fun ε => (gPertEps h ε * gInvPertEps h ε) μ ν) (0 : ℝ) (0 : ℝ) := by
  have hprod : ∀ ε : ℝ, (gPertEps h ε * gInvPertEps h ε) μ ν =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν -
        ε ^ 2 * (h * SpecialRelativity.eta4 * h * SpecialRelativity.eta4) μ ν := by
    intro ε
    have h1 : SpecialRelativity.eta4 * (SpecialRelativity.eta4 * h * SpecialRelativity.eta4) =
        h * SpecialRelativity.eta4 := by
      simp only [← Matrix.mul_assoc, eta4_mul_eta4, Matrix.one_mul]
    have h2 : h * (SpecialRelativity.eta4 * h * SpecialRelativity.eta4) =
        h * SpecialRelativity.eta4 * h * SpecialRelativity.eta4 := by
      simp only [← Matrix.mul_assoc]
    have hmat : gPertEps h ε * gInvPertEps h ε =
        1 - ε ^ 2 • (h * SpecialRelativity.eta4 * h * SpecialRelativity.eta4) := by
      have hsm : ∀ (a b : ℝ) (X : Matrix (Fin 4) (Fin 4) ℝ), a • (b • X) = (a * b) • X :=
        fun a b X => (mul_smul a b X).symm
      unfold gPertEps gInvPertEps
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hsm]
      rw [eta4_mul_eta4, h1, h2, ← sq, sub_add_eq_sub_sub, add_sub_cancel_right]
    rw [hmat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨hprod, ?_⟩
  have hid : HasDerivAt (fun ε : ℝ => ε) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
  have hsq : HasDerivAt (fun ε : ℝ => ε ^ 2) (0 : ℝ) (0 : ℝ) := by
    have hp := hid.fun_pow 2
    refine hp.congr_deriv ?_
    simp
  have hd : HasDerivAt (fun ε => (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν -
      ε ^ 2 * (h * SpecialRelativity.eta4 * h * SpecialRelativity.eta4) μ ν) (0 : ℝ) (0 : ℝ) := by
    refine ((hasDerivAt_const (0 : ℝ) _).fun_sub (hsq.mul_const _)).congr_deriv ?_
    ring
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => hprod ε)

private lemma gInvPertEps_hasDerivAt (h : Matrix (Fin 4) (Fin 4) ℝ) (lam rho : Fin 4) :
    HasDerivAt (fun ε => gInvPertEps h ε lam rho)
      (-(SpecialRelativity.eta4 * h * SpecialRelativity.eta4) lam rho) (0 : ℝ) := by
  have hid : HasDerivAt (fun ε : ℝ => ε) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
  have hfn : (fun ε => gInvPertEps h ε lam rho) =
      (fun ε => SpecialRelativity.eta4 lam rho -
        ε * (SpecialRelativity.eta4 * h * SpecialRelativity.eta4) lam rho) := by
    funext ε; simp [gInvPertEps]
  rw [hfn]
  refine ((hasDerivAt_const (0 : ℝ) _).fun_sub (hid.mul_const _)).congr_deriv ?_
  ring

private lemma dgPertEps_hasDerivAt (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) :
    HasDerivAt (fun ε => dgPertEps dh ε a b c) (dh a b c) (0 : ℝ) := by
  have hid : HasDerivAt (fun ε : ℝ => ε) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
  have hfn : (fun ε => dgPertEps dh ε a b c) = (fun ε => ε * dh a b c) := rfl
  rw [hfn]
  simpa using hid.mul_const (dh a b c)

private lemma gammaPertEps_hasDerivAt (h : Matrix (Fin 4) (Fin 4) ℝ)
    (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (lam mu nu : Fin 4) :
    HasDerivAt (fun ε => gammaPertEps h dh ε lam mu nu) (gammaLin1 dh lam mu nu) (0 : ℝ) := by
  have hterm : ∀ rho : Fin 4,
      HasDerivAt (fun ε => gInvPertEps h ε lam rho *
          (dgPertEps dh ε mu nu rho + dgPertEps dh ε nu mu rho - dgPertEps dh ε rho mu nu))
        (SpecialRelativity.eta4 lam rho * (dh mu nu rho + dh nu mu rho - dh rho mu nu)) (0 : ℝ) := by
    intro rho
    have hg := gInvPertEps_hasDerivAt h lam rho
    have hd := ((dgPertEps_hasDerivAt dh mu nu rho).fun_add
      (dgPertEps_hasDerivAt dh nu mu rho)).fun_sub (dgPertEps_hasDerivAt dh rho mu nu)
    have hmul := hg.fun_mul hd
    refine hmul.congr_deriv ?_
    simp [gInvPertEps, dgPertEps]
  have hsum := HasDerivAt.fun_sum fun rho (_ : rho ∈ Finset.univ) => hterm rho
  have hsc := hsum.const_mul (1 / 2 : ℝ)
  refine hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
  simp [gammaPertEps, koszul4, Finset.mul_sum]

private lemma dgammaPertEps_slice_hasDerivAt
    {h_fn : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {dh_fn : ℝ → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {dh0 : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    {d2h0 : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
    (α : Fin 4) (hh0 : ∀ μ ν, HasDerivAt (fun s => h_fn s μ ν) (dh0 α μ ν) s₀)
    (hdh0_eq : dh_fn s₀ = dh0)
    (hdh : ∀ a μ ν, HasDerivAt (fun s => dh_fn s a μ ν) (d2h0 α a μ ν) s₀)
    (ε : ℝ) (lam mu nu : Fin 4) :
    HasDerivAt (fun s => gammaPertEps (h_fn s) (dh_fn s) ε lam mu nu)
      (dgammaPertEps (h_fn s₀) dh0 d2h0 ε α lam mu nu) s₀ := by
  have hgInv : ∀ rho : Fin 4,
      HasDerivAt (fun s => gInvPertEps (h_fn s) ε lam rho)
        (-(ε • (SpecialRelativity.eta4 * dh0 α * SpecialRelativity.eta4)) lam rho) s₀ := by
    intro rho
    have hmat : ∀ s, (SpecialRelativity.eta4 * h_fn s * SpecialRelativity.eta4) lam rho =
        ∑ a : Fin 4, ∑ b : Fin 4,
          SpecialRelativity.eta4 lam a * h_fn s a b * SpecialRelativity.eta4 b rho := by
      intro s
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hsum : HasDerivAt (fun s => (SpecialRelativity.eta4 * h_fn s * SpecialRelativity.eta4) lam rho)
        ((SpecialRelativity.eta4 * dh0 α * SpecialRelativity.eta4) lam rho) s₀ := by
      have hs : HasDerivAt (fun s => ∑ a : Fin 4, ∑ b : Fin 4,
            SpecialRelativity.eta4 lam a * h_fn s a b * SpecialRelativity.eta4 b rho)
          (∑ a : Fin 4, ∑ b : Fin 4,
            SpecialRelativity.eta4 lam a * dh0 α a b * SpecialRelativity.eta4 b rho) s₀ := by
        refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
        exact ((hh0 a b).const_mul (SpecialRelativity.eta4 lam a)).mul_const
          (SpecialRelativity.eta4 b rho)
      refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
      · exact hmat s
      · simp only [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_comm
    have h2 := (hasDerivAt_const s₀ (SpecialRelativity.eta4 lam rho)).fun_sub (hsum.const_mul ε)
    refine h2.congr_deriv ?_
    simp
  have hdg : ∀ a b c : Fin 4,
      HasDerivAt (fun s => dgPertEps (dh_fn s) ε a b c) (ε * d2h0 α a b c) s₀ := fun a b c => by
    have hfn : (fun s => dgPertEps (dh_fn s) ε a b c) = (fun s => ε * dh_fn s a b c) := rfl
    rw [hfn]
    exact (hdh a b c).const_mul ε
  have hterm : ∀ rho : Fin 4,
      HasDerivAt (fun s => gInvPertEps (h_fn s) ε lam rho *
          (dgPertEps (dh_fn s) ε mu nu rho + dgPertEps (dh_fn s) ε nu mu rho -
            dgPertEps (dh_fn s) ε rho mu nu))
        (-(ε • (SpecialRelativity.eta4 * dh0 α * SpecialRelativity.eta4)) lam rho *
            (dgPertEps dh0 ε mu nu rho + dgPertEps dh0 ε nu mu rho - dgPertEps dh0 ε rho mu nu) +
          gInvPertEps (h_fn s₀) ε lam rho *
            (ε • d2h0 α mu nu rho + ε • d2h0 α nu mu rho - ε • d2h0 α rho mu nu)) s₀ := by
    intro rho
    have hd := ((hdg mu nu rho).fun_add (hdg nu mu rho)).fun_sub (hdg rho mu nu)
    have hm := (hgInv rho).fun_mul hd
    refine hm.congr_deriv ?_
    rw [hdh0_eq]; simp only [Matrix.smul_apply, smul_eq_mul]
  have hsum := HasDerivAt.fun_sum fun rho (_ : rho ∈ Finset.univ) => hterm rho
  have hsc := hsum.const_mul (1 / 2 : ℝ)
  refine hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp [gammaPertEps, koszul4, Finset.mul_sum]

private lemma dgammaPertEps_eps_hasDerivAt (h : Matrix (Fin 4) (Fin 4) ℝ)
    (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (α lam mu nu : Fin 4) :
    HasDerivAt (fun ε => dgammaPertEps h dh d2h ε α lam mu nu)
      (dgammaLin1 d2h α lam mu nu) (0 : ℝ) := by
  have hid : HasDerivAt (fun ε : ℝ => ε) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
  have hquad : ∀ rho : Fin 4,
      HasDerivAt (fun ε => -(ε • (SpecialRelativity.eta4 * dh α * SpecialRelativity.eta4)) lam rho *
          (dgPertEps dh ε mu nu rho + dgPertEps dh ε nu mu rho - dgPertEps dh ε rho mu nu))
        (0 : ℝ) (0 : ℝ) := by
    intro rho
    have ha : HasDerivAt (fun ε =>
        -(ε • (SpecialRelativity.eta4 * dh α * SpecialRelativity.eta4)) lam rho)
        (-(SpecialRelativity.eta4 * dh α * SpecialRelativity.eta4) lam rho) (0 : ℝ) := by
      have hfn : (fun ε => -(ε • (SpecialRelativity.eta4 * dh α * SpecialRelativity.eta4)) lam rho) =
          (fun ε => -(ε * (SpecialRelativity.eta4 * dh α * SpecialRelativity.eta4) lam rho)) := by
        funext ε; simp only [Matrix.smul_apply, smul_eq_mul]
      rw [hfn]
      exact (hid.mul_const _).fun_neg.congr_deriv (by ring)
    have hb := ((dgPertEps_hasDerivAt dh mu nu rho).fun_add
      (dgPertEps_hasDerivAt dh nu mu rho)).fun_sub (dgPertEps_hasDerivAt dh rho mu nu)
    refine (ha.fun_mul hb).congr_deriv ?_
    simp [dgPertEps, Matrix.smul_apply, smul_eq_mul]
  have hlin : ∀ rho : Fin 4,
      HasDerivAt (fun ε => gInvPertEps h ε lam rho *
          (ε • d2h α mu nu rho + ε • d2h α nu mu rho - ε • d2h α rho mu nu))
        (SpecialRelativity.eta4 lam rho *
          (d2h α mu nu rho + d2h α nu mu rho - d2h α rho mu nu)) (0 : ℝ) := by
    intro rho
    have ha := gInvPertEps_hasDerivAt h lam rho
    have hb : HasDerivAt (fun ε => ε • d2h α mu nu rho + ε • d2h α nu mu rho - ε • d2h α rho mu nu)
        (d2h α mu nu rho + d2h α nu mu rho - d2h α rho mu nu) (0 : ℝ) := by
      have hc := ((hid.mul_const (d2h α mu nu rho)).fun_add (hid.mul_const (d2h α nu mu rho))).fun_sub
        (hid.mul_const (d2h α rho mu nu))
      refine hc.congr_deriv ?_
      ring
    refine (ha.fun_mul hb).congr_deriv ?_
    simp [gInvPertEps]
  have hsum := HasDerivAt.fun_sum fun rho (_ : rho ∈ Finset.univ) => (hquad rho).fun_add (hlin rho)
  have hsc := hsum.const_mul (1 / 2 : ℝ)
  refine hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_) |>.congr_deriv ?_
  · simp [dgammaPertEps, Finset.mul_sum]
  · simp [dgammaLin1, Finset.mul_sum]

private lemma einstein4_eps_hasDerivAt (h : Matrix (Fin 4) (Fin 4) ℝ)
    (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) :
    (∀ μ ν : Fin 4,
      HasDerivAt (fun ε => ricci4 (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε) μ ν)
        (ricciLin1 d2h μ ν) (0 : ℝ)) ∧
    HasDerivAt (fun ε => ricciScalar4 (gInvPertEps h ε)
        (ricci4 (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε)))
      (ricciScalarLin1 d2h) (0 : ℝ) ∧
    (∀ μ ν : Fin 4,
      HasDerivAt (fun ε => einstein4 (gPertEps h ε) (gInvPertEps h ε)
          (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε) μ ν)
        (einsteinLin1 d2h μ ν) (0 : ℝ)) := by
  have hgam0 : ∀ lam mu nu : Fin 4, gammaPertEps h dh 0 lam mu nu = 0 := fun lam mu nu => by
    simp [gammaPertEps, koszul4, dgPertEps]
  have hric : ∀ μ ν : Fin 4,
      HasDerivAt (fun ε => ricci4 (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε) μ ν)
        (ricciLin1 d2h μ ν) (0 : ℝ) := by
    intro μ ν
    have hlam : ∀ lam : Fin 4,
        HasDerivAt (fun ε => dgammaPertEps h dh d2h ε lam lam μ ν -
            dgammaPertEps h dh d2h ε ν lam μ lam +
            ∑ sig : Fin 4, gammaPertEps h dh ε lam lam sig * gammaPertEps h dh ε sig μ ν -
            ∑ sig : Fin 4, gammaPertEps h dh ε lam ν sig * gammaPertEps h dh ε sig μ lam)
          (dgammaLin1 d2h lam lam μ ν - dgammaLin1 d2h ν lam μ lam) (0 : ℝ) := by
      intro lam
      have hd := (dgammaPertEps_eps_hasDerivAt h dh d2h lam lam μ ν).fun_sub
        (dgammaPertEps_eps_hasDerivAt h dh d2h ν lam μ lam)
      have hq1 : HasDerivAt (fun ε => ∑ sig : Fin 4,
          gammaPertEps h dh ε lam lam sig * gammaPertEps h dh ε sig μ ν) (0 : ℝ) (0 : ℝ) := by
        have h := HasDerivAt.fun_sum fun sig (_ : sig ∈ Finset.univ) =>
          (gammaPertEps_hasDerivAt h dh lam lam sig).fun_mul (gammaPertEps_hasDerivAt h dh sig μ ν)
        refine h.congr_deriv ?_
        simp [hgam0]
      have hq2 : HasDerivAt (fun ε => ∑ sig : Fin 4,
          gammaPertEps h dh ε lam ν sig * gammaPertEps h dh ε sig μ lam) (0 : ℝ) (0 : ℝ) := by
        have h := HasDerivAt.fun_sum fun sig (_ : sig ∈ Finset.univ) =>
          (gammaPertEps_hasDerivAt h dh lam ν sig).fun_mul (gammaPertEps_hasDerivAt h dh sig μ lam)
        refine h.congr_deriv ?_
        simp [hgam0]
      refine ((hd.fun_add hq1).fun_sub hq2).congr_deriv ?_
      ring
    exact HasDerivAt.fun_sum fun lam (_ : lam ∈ Finset.univ) => hlam lam
  have hric0 : ∀ μ ν : Fin 4, ricci4 (gammaPertEps h dh 0) (dgammaPertEps h dh d2h 0) μ ν = 0 := by
    intro μ ν
    simp [ricci4, gammaPertEps, dgammaPertEps, koszul4, dgPertEps]
  have hsc : HasDerivAt (fun ε => ricciScalar4 (gInvPertEps h ε)
      (ricci4 (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε))) (ricciScalarLin1 d2h) (0 : ℝ) := by
    have hterm : ∀ a b : Fin 4,
        HasDerivAt (fun ε => gInvPertEps h ε a b *
            ricci4 (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε) a b)
          (SpecialRelativity.eta4 a b * ricciLin1 d2h a b) (0 : ℝ) := by
      intro a b
      have hm := (gInvPertEps_hasDerivAt h a b).fun_mul (hric a b)
      refine hm.congr_deriv ?_
      simp [gInvPertEps, hric0 a b]
    have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => hterm a b
    exact hsum
  have hsc0 : ricciScalar4 (gInvPertEps h 0) (ricci4 (gammaPertEps h dh 0) (dgammaPertEps h dh d2h 0)) = 0 := by
    simp [ricciScalar4, hric0]
  have heinst : ∀ μ ν : Fin 4,
      HasDerivAt (fun ε => einstein4 (gPertEps h ε) (gInvPertEps h ε)
          (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε) μ ν)
        (einsteinLin1 d2h μ ν) (0 : ℝ) := by
    intro μ ν
    have hid : HasDerivAt (fun ε : ℝ => ε) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
    have hg : HasDerivAt (fun ε => gPertEps h ε μ ν) (h μ ν) (0 : ℝ) := by
      have hfn : (fun ε => gPertEps h ε μ ν) = (fun ε => SpecialRelativity.eta4 μ ν + ε * h μ ν) := rfl
      rw [hfn]
      exact ((hasDerivAt_const (0 : ℝ) _).fun_add (hid.mul_const _)).congr_deriv (by ring)
    have hprod := (hg.const_mul (1 / 2 : ℝ)).fun_mul hsc
    have hd := (hric μ ν).fun_sub hprod
    refine hd.congr_deriv ?_
    simp [gPertEps, hsc0, einsteinLin1]
  exact ⟨hric, hsc, heinst⟩

private lemma shiftJet2_comm (μ ν : Fin 4) (j : Jet2Sym4) :
    shiftJet2 μ (shiftJet2 ν j) = shiftJet2 ν (shiftJet2 μ j) := by
  ext
  · simp [shiftJet2, j.hess_symm μ ν]
  · simp [shiftJet2]
  · simp [shiftJet2]

private lemma einsteinOp_jet2_eq_einsteinLin1
    (h : Matrix (Fin 4) (Fin 4) ℝ)
    (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hd2_sym : ∀ α β μ ν, d2h α β μ ν = d2h β α μ ν)
    (hd2_mn : ∀ α β μ ν, d2h α β μ ν = d2h α β ν μ) (μ ν : Fin 4) :
    (KKProtonStabilitySpin8PeriodicityAndBianchi.einsteinOp shiftJet2
      (jetOfPert h dh d2h hd2_sym) μ ν).val = einsteinLin1 d2h μ ν := by
  have heta : ∀ a b : Fin 4, SpecialRelativity.eta4 a b =
      if a = b then KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal a else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [SpecialRelativity.eta4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal]
  have heta_d : ∀ a : Fin 4, SpecialRelativity.eta4 a a =
      KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal a := fun a => by simp [heta]
  have hric_op : ∀ a b : Fin 4,
      (KKProtonStabilitySpin8PeriodicityAndBianchi.ricciOp shiftJet2
        (jetOfPert h dh d2h hd2_sym) a b).val = ricciLin1 d2h a b := by
    intro a b
    have hdiv_d : ∀ c d : Fin 4,
        (shiftJet2 c (KKProtonStabilitySpin8PeriodicityAndBianchi.divOp shiftJet2
          (jetOfPert h dh d2h hd2_sym) d)).val =
          ∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h α c α d := by
      intro c d
      simp [KKProtonStabilitySpin8PeriodicityAndBianchi.divOp, map_sum, map_smul, shiftJet2, jetOfPert]
    have hbox_v :
        (KKProtonStabilitySpin8PeriodicityAndBianchi.boxOp shiftJet2
          (jetOfPert h dh d2h hd2_sym a b)).val =
          ∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h α α a b := by
      simp [KKProtonStabilitySpin8PeriodicityAndBianchi.boxOp, shiftJet2, jetOfPert]
    have htr_d :
        (shiftJet2 a (shiftJet2 b (KKProtonStabilitySpin8PeriodicityAndBianchi.trEtaV
          (jetOfPert h dh d2h hd2_sym)))).val =
          ∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h b a α α := by
      simp [KKProtonStabilitySpin8PeriodicityAndBianchi.trEtaV, map_sum, map_smul, shiftJet2, jetOfPert]
    have hval_op :
        (KKProtonStabilitySpin8PeriodicityAndBianchi.ricciOp shiftJet2
          (jetOfPert h dh d2h hd2_sym) a b).val =
        (1 / 2 : ℝ) * ((∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h α a α b) +
          (∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h α b α a) -
          (∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h α α a b) -
          (∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h b a α α)) := by
      simp only [KKProtonStabilitySpin8PeriodicityAndBianchi.ricciOp, Matrix.of_apply]
      change (1 / 2 : ℝ) * ((shiftJet2 a _).val + (shiftJet2 b _).val - _ - _) = _
      rw [hdiv_d a b, hdiv_d b a, hbox_v, htr_d]
    have hval_lin : ricciLin1 d2h a b =
        (1 / 2 : ℝ) * ((∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h α a α b) +
          (∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h α b α a) -
          (∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h α α a b) -
          (∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * d2h b a α α)) := by
      unfold ricciLin1 dgammaLin1
      have hlam_sum : ∀ lam : Fin 4,
          (1 / 2 : ℝ) * ∑ rho : Fin 4, SpecialRelativity.eta4 lam rho *
              (d2h lam a b rho + d2h lam b a rho - d2h lam rho a b) -
          (1 / 2 : ℝ) * ∑ rho : Fin 4, SpecialRelativity.eta4 lam rho *
              (d2h b a lam rho + d2h b lam a rho - d2h b rho a lam) =
          (1 / 2 : ℝ) * KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal lam *
            (d2h lam a lam b + d2h lam b lam a - d2h lam lam a b - d2h b a lam lam) := by
        intro lam
        rw [Finset.sum_eq_single lam
          (fun rho _ hne => by simp only [heta lam rho, hne.symm, ↓reduceIte, zero_mul])
          (fun h => (h (Finset.mem_univ lam)).elim)]
        rw [Finset.sum_eq_single lam
          (fun rho _ hne => by simp only [heta lam rho, hne.symm, ↓reduceIte, zero_mul])
          (fun h => (h (Finset.mem_univ lam)).elim)]
        rw [heta_d lam, hd2_mn lam a b lam, hd2_mn lam b a lam]
        ring
      simp_rw [hlam_sum]
      have hhalf : ∀ x y z w : Fin 4 → ℝ,
          ∑ lam : Fin 4, (1 / 2 : ℝ) * KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal lam *
            (x lam + y lam - z lam - w lam) =
          (1 / 2 : ℝ) * ((∑ lam, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal lam * x lam) +
            (∑ lam, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal lam * y lam) -
            (∑ lam, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal lam * z lam) -
            (∑ lam, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal lam * w lam)) := by
        intro x y z w
        simp only [Finset.mul_sum, mul_sub, mul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, mul_assoc]
      exact hhalf (fun lam => d2h lam a lam b) (fun lam => d2h lam b lam a)
        (fun lam => d2h lam lam a b) (fun lam => d2h b a lam lam)
    rw [hval_op, hval_lin]
  have hsc_op :
      (KKProtonStabilitySpin8PeriodicityAndBianchi.ricciScalarOp shiftJet2
        (jetOfPert h dh d2h hd2_sym)).val = ricciScalarLin1 d2h := by
    unfold KKProtonStabilitySpin8PeriodicityAndBianchi.ricciScalarOp
      KKProtonStabilitySpin8PeriodicityAndBianchi.trEtaV ricciScalarLin1
    have hsum_val : ∀ (f : Fin 4 → Jet2Sym4), (∑ α : Fin 4, f α).val = ∑ α : Fin 4, (f α).val :=
      fun f => jet2_sum_val Finset.univ f
    change (∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α •
      KKProtonStabilitySpin8PeriodicityAndBianchi.ricciOp shiftJet2 (jetOfPert h dh d2h hd2_sym) α α).val = _
    rw [hsum_val]
    have hlhs : (∑ α : Fin 4,
        (KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α •
          KKProtonStabilitySpin8PeriodicityAndBianchi.ricciOp shiftJet2 (jetOfPert h dh d2h hd2_sym) α α).val) =
        ∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * ricciLin1 d2h α α := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [jet2_smul_val, hric_op α α]
    have hrhs : (∑ a : Fin 4, ∑ b : Fin 4, SpecialRelativity.eta4 a b * ricciLin1 d2h a b) =
        ∑ α : Fin 4, KKProtonStabilitySpin8PeriodicityAndBianchi.etaVal α * ricciLin1 d2h α α := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single α
        (fun b _ hne => by simp only [heta α b, hne.symm, ↓reduceIte, zero_mul])
        (fun h => (h (Finset.mem_univ α)).elim)]
      rw [heta_d α]
    rw [hlhs, hrhs]
  simp only [KKProtonStabilitySpin8PeriodicityAndBianchi.einsteinOp, Matrix.of_apply, einsteinLin1,
    jet2_sub_val, jet2_smul_val, hric_op μ ν, hsc_op, heta μ ν]
  simp only [mul_assoc]

private lemma einsteinLin1_hbar_decomp
    (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hd2_sym : ∀ α β μ ν, d2h α β μ ν = d2h β α μ ν)
    (hd2_mn : ∀ α β μ ν, d2h α β μ ν = d2h α β ν μ) (μ ν : Fin 4) :
    einsteinLin1 d2h μ ν =
      -(1 / 2 : ℝ) * (∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν) +
      (1 / 2 : ℝ) * ((∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h μ α α ν) +
        (∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h ν α α μ) -
        SpecialRelativity.eta4 μ ν *
          ∑ β : Fin 4, SpecialRelativity.eta4 β β *
            ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h β α α β) := by
  have heta : ∀ a b : Fin 4, SpecialRelativity.eta4 a b =
      if a = b then SpecialRelativity.eta4 a a else 0 := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [SpecialRelativity.eta4]
  have heta_sq : ∀ a : Fin 4, SpecialRelativity.eta4 a a * SpecialRelativity.eta4 a a = 1 := fun a => by
    fin_cases a <;> simp [SpecialRelativity.eta4]
  let e : Fin 4 → ℝ := fun a => SpecialRelativity.eta4 a a
  let tr : Fin 4 → Fin 4 → ℝ := fun α β => ∑ c : Fin 4, e c * d2h α β c c
  have htr_sym : ∀ a b, tr a b = tr b a := fun a b =>
    Finset.sum_congr rfl fun c _ => by rw [hd2_sym a b c c]
  have hric_eq : ∀ a b : Fin 4, ricciLin1 d2h a b =
      (1 / 2 : ℝ) * ((∑ α : Fin 4, e α * d2h a α α b) + (∑ α : Fin 4, e α * d2h b α α a) -
        (∑ α : Fin 4, e α * d2h α α a b) - tr a b) := by
    intro a b
    unfold ricciLin1 dgammaLin1
    have hlam : ∀ lam : Fin 4,
        (1 / 2 : ℝ) * ∑ rho : Fin 4, SpecialRelativity.eta4 lam rho *
            (d2h lam a b rho + d2h lam b a rho - d2h lam rho a b) -
        (1 / 2 : ℝ) * ∑ rho : Fin 4, SpecialRelativity.eta4 lam rho *
            (d2h b a lam rho + d2h b lam a rho - d2h b rho a lam) =
        (1 / 2 : ℝ) * (e lam * d2h a lam lam b + e lam * d2h b lam lam a -
          e lam * d2h lam lam a b - e lam * d2h a b lam lam) := by
      intro lam
      rw [Finset.sum_eq_single lam
        (fun rho _ hne => by simp only [heta lam rho, hne.symm, ↓reduceIte, zero_mul])
        (fun h => (h (Finset.mem_univ lam)).elim)]
      rw [Finset.sum_eq_single lam
        (fun rho _ hne => by simp only [heta lam rho, hne.symm, ↓reduceIte, zero_mul])
        (fun h => (h (Finset.mem_univ lam)).elim)]
      dsimp only [e]
      rw [hd2_mn lam a b lam, hd2_sym lam a lam b, hd2_mn lam b a lam, hd2_sym lam b lam a,
        hd2_sym b a lam lam]
      ring
    simp_rw [hlam]
    have hsplit : ∀ x y z w : Fin 4 → ℝ,
        ∑ lam : Fin 4, (1 / 2 : ℝ) * (e lam * x lam + e lam * y lam - e lam * z lam - e lam * w lam) =
        (1 / 2 : ℝ) * ((∑ lam, e lam * x lam) + (∑ lam, e lam * y lam) -
          (∑ lam, e lam * z lam) - (∑ lam, e lam * w lam)) := by
      intro x y z w
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact hsplit (fun lam => d2h a lam lam b) (fun lam => d2h b lam lam a)
      (fun lam => d2h lam lam a b) (fun lam => d2h a b lam lam)
  have hsc_eq : ricciScalarLin1 d2h =
      (∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2h β α α β) - (∑ α : Fin 4, e α * tr α α) := by
    unfold ricciScalarLin1
    have hs : (∑ a : Fin 4, ∑ b : Fin 4, SpecialRelativity.eta4 a b * ricciLin1 d2h a b) =
        ∑ β : Fin 4, e β * ricciLin1 d2h β β := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a
        (fun b _ hne => by simp only [heta a b, hne.symm, ↓reduceIte, zero_mul])
        (fun h => (h (Finset.mem_univ a)).elim)]
    rw [hs]
    simp_rw [hric_eq]
    have h1 : (∑ β : Fin 4, e β * ((1 / 2 : ℝ) *
        ((∑ α : Fin 4, e α * d2h β α α β) + (∑ α : Fin 4, e α * d2h β α α β) -
          (∑ α : Fin 4, e α * d2h α α β β) - tr β β))) =
        (∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2h β α α β) -
        (1 / 2 : ℝ) * (∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2h α α β β) -
        (1 / 2 : ℝ) * (∑ β : Fin 4, e β * tr β β) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have ha : (∑ β : Fin 4, e β * ((1 / 2 : ℝ) * ∑ α : Fin 4, e α * d2h β α α β)) =
          (1 / 2 : ℝ) * ∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2h β α α β := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hb : (∑ β : Fin 4, e β * ((1 / 2 : ℝ) * ∑ α : Fin 4, e α * d2h α α β β)) =
          (1 / 2 : ℝ) * ∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2h α α β β := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hc : (∑ β : Fin 4, e β * ((1 / 2 : ℝ) * tr β β)) =
          (1 / 2 : ℝ) * ∑ β : Fin 4, e β * tr β β := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [ha, hb, hc]; ring
    have h2 : (∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2h α α β β) = ∑ α : Fin 4, e α * tr α α := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [tr]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [h1, h2]; ring
  have hbox : (∑ α : Fin 4, e α * d2hbar d2h α α μ ν) =
      (∑ α : Fin 4, e α * d2h α α μ ν) -
        (1 / 2 : ℝ) * SpecialRelativity.eta4 μ ν * ∑ α : Fin 4, e α * tr α α := by
    unfold d2hbar
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [tr]; ring
  have hdiv : ∀ a b : Fin 4, (∑ α : Fin 4, e α * d2hbar d2h a α α b) =
      (∑ α : Fin 4, e α * d2h a α α b) - (1 / 2 : ℝ) * tr a b := by
    intro a b
    unfold d2hbar
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single b
      (fun α _ hne => by simp only [heta α b, hne, ↓reduceIte, mul_zero, zero_mul])
      (fun h => (h (Finset.mem_univ b)).elim)]
    calc e b * ((1 / 2 : ℝ) * SpecialRelativity.eta4 b b * ∑ c : Fin 4, SpecialRelativity.eta4 c c * d2h a b c c)
        = (1 / 2 : ℝ) * (e b * e b) * tr a b := by dsimp only [e, tr]; ring
      _ = (1 / 2 : ℝ) * tr a b := by rw [heta_sq b, mul_one]
  have hdivdiv : (∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2hbar d2h β α α β) =
      (∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2h β α α β) -
        (1 / 2 : ℝ) * ∑ β : Fin 4, e β * tr β β := by
    simp_rw [hdiv, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  change einsteinLin1 d2h μ ν = -(1 / 2 : ℝ) * (∑ α : Fin 4, e α * d2hbar d2h α α μ ν) +
    (1 / 2 : ℝ) * ((∑ α : Fin 4, e α * d2hbar d2h μ α α ν) +
      (∑ α : Fin 4, e α * d2hbar d2h ν α α μ) -
      SpecialRelativity.eta4 μ ν *
        ∑ β : Fin 4, e β * ∑ α : Fin 4, e α * d2hbar d2h β α α β)
  rw [hbox, hdiv μ ν, hdiv ν μ, hdivdiv, htr_sym ν μ]
  unfold einsteinLin1
  rw [hric_eq μ ν, hsc_eq]
  ring

private lemma einsteinLin1_harmonic_wave
    (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hd2_sym : ∀ α β μ ν, d2h α β μ ν = d2h β α μ ν)
    (hd2_mn : ∀ α β μ ν, d2h α β μ ν = d2h α β ν μ)
    (hharm : ∀ β ν : Fin 4, ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h β α α ν = 0)
    (G : ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    einsteinLin1 d2h μ ν = -(1 / 2 : ℝ) * ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν ∧
    (einsteinLin1 d2h μ ν = 8 * Real.pi * G * T μ ν ↔
      ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν = -16 * Real.pi * G * T μ ν) := by
  have heq := einsteinLin1_hbar_decomp d2h hd2_sym hd2_mn μ ν
  rw [hharm μ ν, hharm ν μ] at heq
  have hsum : (∑ β : Fin 4, SpecialRelativity.eta4 β β *
      ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h β α α β) = 0 :=
    Finset.sum_eq_zero fun β _ => by rw [hharm β β, mul_zero]
  rw [hsum, mul_zero, add_zero, sub_zero, mul_zero, add_zero] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  constructor
  · intro h
    calc ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν
        = -2 * (-(1 / 2 : ℝ) * ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν) := by ring
      _ = -2 * (8 * Real.pi * G * T μ ν) := by rw [h]
      _ = -16 * Real.pi * G * T μ ν := by ring
  · intro h; rw [h]; ring

private lemma static_shift_momentum_constraint
    (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hd2_sym : ∀ α β μ ν, d2h α β μ ν = d2h β α μ ν)
    (_hd2_mn : ∀ α β μ ν, d2h α β μ ν = d2h α β ν μ)
    (hstat : ∀ β μ ν, d2h 0 β μ ν = 0)
    (i : Fin 3) :
    einsteinLin1 d2h 0 i.succ =
      -(1 / 2 : ℝ) * (d2h 1 1 0 i.succ + d2h 2 2 0 i.succ + d2h 3 3 0 i.succ) +
      (1 / 2 : ℝ) * (d2h i.succ 1 0 1 + d2h i.succ 2 0 2 + d2h i.succ 3 0 3) := by
  have heta0i : SpecialRelativity.eta4 0 i.succ = 0 := by
    fin_cases i <;> simp [SpecialRelativity.eta4]
  unfold einsteinLin1 ricciLin1 dgammaLin1
  rw [heta0i, mul_zero, zero_mul, sub_zero]
  have hs0 : ∀ β μ ν, d2h β 0 μ ν = 0 := fun β μ ν => by rw [hd2_sym β 0 μ ν, hstat]
  have ha21 : ∀ μ ν, d2h 2 1 μ ν = d2h 1 2 μ ν := fun μ ν => hd2_sym 2 1 μ ν
  have ha31 : ∀ μ ν, d2h 3 1 μ ν = d2h 1 3 μ ν := fun μ ν => hd2_sym 3 1 μ ν
  have ha32 : ∀ μ ν, d2h 3 2 μ ν = d2h 2 3 μ ν := fun μ ν => hd2_sym 3 2 μ ν
  fin_cases i
  · simp [SpecialRelativity.eta4, Fin.sum_univ_four, hstat, hs0, ha21, ha31]; ring
  · simp [SpecialRelativity.eta4, Fin.sum_univ_four, hstat, hs0, ha21, ha32]; ring
  · simp [SpecialRelativity.eta4, Fin.sum_univ_four, hstat, hs0, ha31, ha32]; ring

private lemma moving_source_L1Boost4_match (ρ G U : ℝ) (w : Fin 3 → ℝ)
    (ddU : Fin 3 → Fin 3 → ℝ)
    (hlapU : lap3Sym ddU = -4 * Real.pi * G * ρ) :
    (∀ i : Fin 3,
      ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * T_dustStatic ρ *
        SchwarzschildAndEinstein.L1Boost4 w) 0 0 = T_movingO1 ρ w 0 0 ∧
      ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * T_dustStatic ρ *
        SchwarzschildAndEinstein.L1Boost4 w) 0 i.succ = T_movingO1 ρ w 0 i.succ ∧
      ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * T_dustStatic ρ *
        SchwarzschildAndEinstein.L1Boost4 w) i.succ 0 = T_movingO1 ρ w i.succ 0) ∧
    (4 * lap3Sym ddU = -16 * Real.pi * G * T_movingO1 ρ w 0 0 ∧
      ∀ i : Fin 3, -(4 * w i) * lap3Sym ddU = -16 * Real.pi * G * T_movingO1 ρ w 0 i.succ) ∧
    (∀ i : Fin 3,
      hbarMovingO1 U w 0 i.succ -
        (1 / 2 : ℝ) * SpecialRelativity.eta4 0 i.succ *
          (∑ α : Fin 4, SpecialRelativity.eta4 α α * hbarMovingO1 U w α α) =
        ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * SchwarzschildAndEinstein.gStaticPPN4 1 U *
          SchwarzschildAndEinstein.L1Boost4 w) 0 i.succ ∧
      ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * SchwarzschildAndEinstein.gStaticPPN4 1 U *
        SchwarzschildAndEinstein.L1Boost4 w) 0 i.succ =
        SchwarzschildAndEinstein.ppnGravitomagCoeff SchwarzschildAndEinstein.ppnGR * U * w i) := by
  have hP := SchwarzschildAndEinstein.PostNewtonianParameters_EddingtonRobertson_WillNordtvedt_And_BoostedFlow
  refine ⟨fun i => ?_, ⟨?_, fun i => ?_⟩, fun i => ?_⟩
  · fin_cases i <;>
    · simp [SchwarzschildAndEinstein.L1Boost4, T_dustStatic, T_movingO1, Matrix.mul_apply,
        Fin.sum_univ_four]; ring
  · simp [T_movingO1]; rw [hlapU]; ring
  · fin_cases i <;>
    · simp [T_movingO1]; rw [hlapU]; ring
  · have hbo := (hP.2.2.2.1 1 U w i).2.2.1
    have heta0i : SpecialRelativity.eta4 0 i.succ = 0 := by fin_cases i <;> simp [SpecialRelativity.eta4]
    have hcoeff : SchwarzschildAndEinstein.ppnGravitomagCoeff SchwarzschildAndEinstein.ppnGR = -4 :=
      hP.2.2.1.2.1
    have hhb : hbarMovingO1 U w 0 i.succ = -4 * U * w i := by
      fin_cases i <;> simp [hbarMovingO1]
    rw [heta0i, hhb, hbo, hcoeff]
    refine ⟨by ring, by ring⟩


/-! ## §3. Einstein-Infeld-Hoffmann: Dust Geodesic Law & `1PN` Binary EIH (`CRY-071`) -/

/-- Covariant derivative of a contravariant vector `nabla_mu V^nu`. -/
def covDerivVec4 (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (dV : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  dV μ ν + ∑ σ : Fin 4, Γ ν μ σ * V σ

/-- Covariant divergence `nabla_mu V^mu`. -/
def divCovVec4 (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (dV : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, covDerivVec4 Γ V dV μ μ

/-- Covariant derivative of a `(2,0)` tensor `nabla_lam T^{mu nu}`. -/
def covDeriv2Up4 (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ)
    (dT : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (lam μ ν : Fin 4) : ℝ :=
  dT lam μ ν + ∑ σ : Fin 4, (Γ μ lam σ * T σ ν + Γ ν lam σ * T μ σ)

/-- Covariant divergence `nabla_mu T^{mu nu}`. -/
def divCov2Up4 (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ)
    (dT : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, covDeriv2Up4 Γ T dT μ μ ν

/-- Covariant `4`-acceleration `u^mu nabla_mu u^nu`. -/
def accelCov4 (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ)
    (du : Fin 4 → Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, u μ * covDerivVec4 Γ u du μ ν

/-- Covariant `4`-velocity `u_nu = sum_sigma g_{nu sigma} u^sigma`. -/
def uCov4 (g : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, g ν σ * u σ

/-- Pressureless dust stress-energy tensor `T^{mu nu} = rho u^mu u^nu`. -/
def T_dust4 (ρ : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ρ * u μ * u ν

/-- Partial derivatives `d_lam T_dust^{mu nu}` via product rule. -/
def dT_dust4 (ρ : ℝ) (dρ : Fin 4 → ℝ) (u : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ)
    (lam : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => dρ lam * u μ * u ν + ρ * du lam μ * u ν + ρ * u μ * du lam ν

/-- Partial derivatives `d_mu (rho u^nu)`. -/
def dJ_dust4 (ρ : ℝ) (dρ : Fin 4 → ℝ) (u : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) : ℝ :=
  dρ μ * u ν + ρ * du μ ν

/-- `1PN` two-body Einstein-Infeld-Hoffmann Lagrangian `L_EIH` (`c = 1`). -/
noncomputable def L_EIH (G m₁ m₂ : ℝ) (x₁ x₂ v₁ v₂ : Fin 3 → ℝ) : ℝ :=
  let rVec : Fin 3 → ℝ := fun i => x₁ i - x₂ i
  let r2 := dot3R rVec rVec
  let r := Real.sqrt r2
  let v1sq := dot3R v₁ v₁
  let v2sq := dot3R v₂ v₂
  (1 / 2 : ℝ) * m₁ * v1sq + (1 / 2 : ℝ) * m₂ * v2sq + G * m₁ * m₂ / r +
    (1 / 8 : ℝ) * (m₁ * v1sq ^ 2 + m₂ * v2sq ^ 2) +
    (G * m₁ * m₂ / (2 * r)) *
      (3 * (v1sq + v2sq) - 7 * dot3R v₁ v₂ -
        dot3R rVec v₁ * dot3R rVec v₂ / r2 - G * (m₁ + m₂) / r)

/-- Exact spatial gradient `dL_EIH / dr_i` wrt separation `r = x_1 - x_2`. -/
noncomputable def dL_EIH_dr (G m₁ m₂ : ℝ) (rVec v₁ v₂ : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let r2 := dot3R rVec rVec
  let r := Real.sqrt r2
  let v1sq := dot3R v₁ v₁
  let v2sq := dot3R v₂ v₂
  let K := 3 * (v1sq + v2sq) - 7 * dot3R v₁ v₂
  let rv1 := dot3R rVec v₁
  let rv2 := dot3R rVec v₂
  (-(G * m₁ * m₂ * rVec i / (r2 * r))) -
    (G * m₁ * m₂ / 2) * (K * rVec i / (r2 * r)) -
    (G * m₁ * m₂ / 2) * ((v₁ i * rv2 + rv1 * v₂ i) / (r2 * r) -
      3 * rv1 * rv2 * rVec i / (r2 ^ 2 * r)) +
    G ^ 2 * m₁ * m₂ * (m₁ + m₂) * rVec i / r2 ^ 2

/-- Regularized quotient `L_EIH / m_1` allowing `m_1 = 0, v_2 = 0` test-mass limit. -/
noncomputable def L_EIH_div_m1 (G m₁ m₂ : ℝ) (x₁ x₂ v₁ v₂ : Fin 3 → ℝ) : ℝ :=
  let rVec : Fin 3 → ℝ := fun i => x₁ i - x₂ i
  let r2 := dot3R rVec rVec
  let r := Real.sqrt r2
  let v1sq := dot3R v₁ v₁
  let v2sq := dot3R v₂ v₂
  (1 / 2 : ℝ) * v1sq + (1 / 2 : ℝ) * (m₂ / m₁) * v2sq + G * m₂ / r +
    (1 / 8 : ℝ) * (v1sq ^ 2 + (m₂ / m₁) * v2sq ^ 2) +
    (G * m₂ / (2 * r)) *
      (3 * (v1sq + v2sq) - 7 * dot3R v₁ v₂ -
        dot3R rVec v₁ * dot3R rVec v₂ / r2 - G * (m₁ + m₂) / r)

/-- Exact isotropic Schwarzschild test-particle Lagrangian `1 - sqrt(-g00IsoU U - gijIsoU U * v^2)`. -/
noncomputable def L_iso_test (U vsq : ℝ) : ℝ :=
  1 - Real.sqrt (-SchwarzschildAndEinstein.g00IsoU U - SchwarzschildAndEinstein.gijIsoU U * vsq)

/-- Reduced `1PN` center-of-mass Lagrangian `L_COM / mu` (`M = m_1 + m_2`, `nu = mu / M`). -/
noncomputable def L_COM_norm (G M ν : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  let r2 := dot3R r r
  let rNorm := Real.sqrt r2
  let vsq := dot3R v v
  (1 / 2 : ℝ) * vsq + G * M / rNorm + (1 / 8 : ℝ) * (1 - 3 * ν) * vsq ^ 2 +
    (G * M / (2 * rNorm)) * ((3 + ν) * vsq + ν * (dot3R r v ^ 2 / r2) - G * M / rNorm)

/-- `1PN` COM angular momentum `h(u, u', X, eps)` (`X = r^2 phi_dot`, `eps = 1/c^2`). -/
noncomputable def h_COM_1PN (G M ν u u' X eps : ℝ) : ℝ :=
  X * (1 + eps * ((1 / 2 : ℝ) * (1 - 3 * ν) * X ^ 2 * (u' ^ 2 + u ^ 2) + (3 + ν) * G * M * u))

/-- `1PN` COM conserved energy `E(u, u', X, eps)` (`eps = 1/c^2`). -/
noncomputable def E_COM_1PN (G M ν u u' X eps : ℝ) : ℝ :=
  (1 / 2 : ℝ) * X ^ 2 * (u' ^ 2 + u ^ 2) - G * M * u +
    eps * ((3 / 8 : ℝ) * (1 - 3 * ν) * (X ^ 2 * (u' ^ 2 + u ^ 2)) ^ 2 +
      (1 / 2 : ℝ) * G * M * u * ((3 + ν) * X ^ 2 * (u' ^ 2 + u ^ 2) + ν * X ^ 2 * u' ^ 2 + G * M * u))

/-- Exact `1PN` EIH Binet first integral for general mass ratio `nu`. -/
noncomputable def binetFirstIntegral_EIH (E h G M ν eps u u' : ℝ) : ℝ :=
  u' ^ 2 + u ^ 2 - (2 * E / h ^ 2 + 2 * G * M * u / h ^ 2) -
    eps * (((1 - 3 * ν) * E ^ 2 + (8 - 6 * ν) * G * M * E * u +
      (6 - 3 * ν) * (G * M) ^ 2 * u ^ 2) / h ^ 2 + ν * G * M * u ^ 3)

/-- `1PN` EIH Poincare-Lindstedt orbit `u_EIH(phi)` with mass-ratio parameter `nu`. -/
noncomputable def uEIH (p e eps_p ν k φ : ℝ) : ℝ :=
  (1 / p) * (1 + e * Real.cos ((1 - k * eps_p) * φ)) +
    (eps_p / p) * ((6 - (3 / 2 : ℝ) * ν + (3 / 4 : ℝ) * ν * e ^ 2) -
      (1 / 4 : ℝ) * ν * e ^ 2 * Real.cos (2 * φ))

/-- First angular derivative `du_EIH / dphi`. -/
noncomputable def uEIH' (p e eps_p ν k φ : ℝ) : ℝ :=
  -(e * (1 - k * eps_p) / p) * Real.sin ((1 - k * eps_p) * φ) +
    ((1 / 2 : ℝ) * eps_p * ν * e ^ 2 / p) * Real.sin (2 * φ)

/-- Second angular derivative `d^2 u_EIH / dphi^2`. -/
noncomputable def uEIH'' (p e eps_p ν k φ : ℝ) : ℝ :=
  -(e * (1 - k * eps_p) ^ 2 / p) * Real.cos ((1 - k * eps_p) * φ) +
    (eps_p * ν * e ^ 2 / p) * Real.cos (2 * φ)

/-- Exact `1PN` EIH Binet ODE residual `u'' + (1 - (6 - 3*nu)*eps_p)*u - 1/p - (3/2)*nu*p*eps_p*u^2`. -/
noncomputable def binetResidualEIH (p e eps_p ν k φ : ℝ) : ℝ :=
  uEIH'' p e eps_p ν k φ + (1 - (6 - 3 * ν) * eps_p) * uEIH p e eps_p ν k φ -
    1 / p - (3 / 2 : ℝ) * ν * p * eps_p * uEIH p e eps_p ν k φ ^ 2

/-- `1PN` binary periastron advance per orbit `6 pi G (m_1 + m_2) / (a (1 - e^2))`. -/
noncomputable def periastronAdvance1PN (G m₁ m₂ a e : ℝ) : ℝ :=
  6 * Real.pi * G * (m₁ + m₂) / (a * (1 - e ^ 2))

private lemma dust_norm_ortho
    (g : Matrix (Fin 4) (Fin 4) ℝ) (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ)
    (hg_sym : ∀ a b, g a b = g b a)
    (hcomp : ∀ lam a b, dg lam a b = ∑ σ : Fin 4, (Γ σ lam a * g σ b + Γ σ lam b * g a σ))
    (hnorm_d : ∀ lam, ∑ a : Fin 4, ∑ b : Fin 4,
      (dg lam a b * u a * u b + g a b * du lam a * u b + g a b * u a * du lam b) = 0) :
    ∀ ν : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * covDerivVec4 Γ u du ν b = 0 := by
  intro lam
  have hd := hnorm_d lam
  have hsplit : (∑ a : Fin 4, ∑ b : Fin 4,
      (dg lam a b * u a * u b + g a b * du lam a * u b + g a b * u a * du lam b)) =
      (∑ a : Fin 4, ∑ b : Fin 4, dg lam a b * u a * u b) +
      2 * (∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * du lam b) := by
    have hsw : (∑ a : Fin 4, ∑ b : Fin 4, g a b * du lam a * u b) =
        ∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * du lam b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hg_sym a b]; ring
    simp_rw [Finset.sum_add_distrib]
    rw [hsw]; ring
  have hdg : (∑ a : Fin 4, ∑ b : Fin 4, dg lam a b * u a * u b) =
      2 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ σ : Fin 4, g a b * u a * (Γ b lam σ * u σ) := by
    have h1 : ∀ a b : Fin 4, dg lam a b * u a * u b =
        ∑ σ : Fin 4, (Γ σ lam a * g σ b * u a * u b + Γ σ lam b * g a σ * u a * u b) := by
      intro a b
      rw [hcomp lam a b, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    have ha1 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ σ : Fin 4, Γ σ lam a * g σ b * u a * u b) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ σ : Fin 4, g a b * u a * (Γ b lam σ * u σ) := by
      -- Swap `a` and `b` (`a -> σ`, `b -> a`, `σ -> b`)
      calc (∑ a : Fin 4, ∑ b : Fin 4, ∑ σ : Fin 4, Γ σ lam a * g σ b * u a * u b)
          = ∑ b : Fin 4, ∑ a : Fin 4, ∑ σ : Fin 4, Γ σ lam a * g σ b * u a * u b := Finset.sum_comm
        _ = ∑ b : Fin 4, ∑ σ : Fin 4, ∑ a : Fin 4, Γ σ lam a * g σ b * u a * u b := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ σ : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4, Γ σ lam a * g σ b * u a * u b := Finset.sum_comm
        _ = ∑ σ : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4, g b σ * u b * (Γ σ lam a * u a) := by
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun a _ => by rw [hg_sym σ b]; ring
        _ = ∑ b : Fin 4, ∑ σ : Fin 4, ∑ a : Fin 4, g b σ * u b * (Γ σ lam a * u a) := Finset.sum_comm
    have ha2 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ σ : Fin 4, Γ σ lam b * g a σ * u a * u b) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ σ : Fin 4, g a b * u a * (Γ b lam σ * u σ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun b _ => by ring
    rw [ha1, ha2]; ring
  rw [hsplit, hdg] at hd
  have hsum_cov : (∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * covDerivVec4 Γ u du lam b) =
      (∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * du lam b) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ σ : Fin 4, g a b * u a * (Γ b lam σ * u σ)) := by
    unfold covDerivVec4
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  linarith

private lemma dust_divergence_forces_continuity_and_geodesic
    (g : Matrix (Fin 4) (Fin 4) ℝ) (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (dρ : Fin 4 → ℝ)
    (u : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ)
    (hg_sym : ∀ a b, g a b = g b a)
    (hcomp : ∀ lam a b, dg lam a b = ∑ σ : Fin 4, (Γ σ lam a * g σ b + Γ σ lam b * g a σ))
    (hnorm : ∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * u b = -1)
    (hnorm_d : ∀ lam, ∑ a : Fin 4, ∑ b : Fin 4,
      (dg lam a b * u a * u b + g a b * du lam a * u b + g a b * u a * du lam b) = 0) :
    (∀ ν : Fin 4,
      divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν =
        divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) * u ν + ρ * accelCov4 Γ u du ν) ∧
    (∑ ν : Fin 4, uCov4 g u ν * accelCov4 Γ u du ν = 0) ∧
    (∑ ν : Fin 4, uCov4 g u ν * divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν =
      -divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du)) ∧
    ((∀ ν : Fin 4, divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν = 0) →
      divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) = 0 ∧
      (ρ ≠ 0 → ∀ ν : Fin 4, accelCov4 Γ u du ν = 0)) := by
  have hdecomp : ∀ ν : Fin 4,
      divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν =
        divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) * u ν + ρ * accelCov4 Γ u du ν := by
    intro ν
    have hL : divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν =
        (∑ μ : Fin 4, dρ μ * u μ * u ν) + (∑ μ : Fin 4, ρ * du μ μ * u ν) +
        (∑ μ : Fin 4, ρ * u μ * du μ ν) +
        (∑ μ : Fin 4, ∑ σ : Fin 4, Γ μ μ σ * (ρ * u σ * u ν)) +
        (∑ μ : Fin 4, ∑ σ : Fin 4, Γ ν μ σ * (ρ * u μ * u σ)) := by
      unfold divCov2Up4 covDeriv2Up4 T_dust4 dT_dust4
      simp only [Matrix.of_apply, Finset.sum_add_distrib]
      ring
    have hR : divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) * u ν + ρ * accelCov4 Γ u du ν =
        (∑ μ : Fin 4, dρ μ * u μ * u ν) + (∑ μ : Fin 4, ρ * du μ μ * u ν) +
        (∑ μ : Fin 4, ρ * u μ * du μ ν) +
        (∑ μ : Fin 4, ∑ σ : Fin 4, Γ μ μ σ * (ρ * u σ * u ν)) +
        (∑ μ : Fin 4, ∑ σ : Fin 4, Γ ν μ σ * (ρ * u μ * u σ)) := by
      have hdiv_term : divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) * u ν =
          (∑ μ : Fin 4, dρ μ * u μ * u ν) + (∑ μ : Fin 4, ρ * du μ μ * u ν) +
          (∑ μ : Fin 4, ∑ σ : Fin 4, Γ μ μ σ * (ρ * u σ * u ν)) := by
        unfold divCovVec4 covDerivVec4 dJ_dust4
        rw [Finset.sum_mul]
        have hsum_step : (∑ μ : Fin 4, (dρ μ * u μ + ρ * du μ μ +
              ∑ σ : Fin 4, Γ μ μ σ * (ρ • u) σ) * u ν) =
            ∑ μ : Fin 4, (dρ μ * u μ * u ν + ρ * du μ μ * u ν +
              ∑ σ : Fin 4, Γ μ μ σ * (ρ * u σ * u ν)) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [add_mul, add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsum_step, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hacc_term : ρ * accelCov4 Γ u du ν =
          (∑ μ : Fin 4, ρ * u μ * du μ ν) +
          (∑ μ : Fin 4, ∑ σ : Fin 4, Γ ν μ σ * (ρ * u μ * u σ)) := by
        unfold accelCov4 covDerivVec4
        rw [Finset.mul_sum]
        have hsum_step : (∑ μ : Fin 4, ρ * (u μ * (du μ ν + ∑ σ : Fin 4, Γ ν μ σ * u σ))) =
            ∑ μ : Fin 4, (ρ * u μ * du μ ν + ∑ σ : Fin 4, Γ ν μ σ * (ρ * u μ * u σ)) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1; · ring
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hsum_step, Finset.sum_add_distrib]
      rw [hdiv_term, hacc_term]; ring
    rw [hL, hR]
  have horth_lam := dust_norm_ortho g dg Γ u du hg_sym hcomp hnorm_d
  have horth_a : ∑ ν : Fin 4, uCov4 g u ν * accelCov4 Γ u du ν = 0 := by
    unfold uCov4 accelCov4
    have hre : (∑ ν : Fin 4, (∑ σ : Fin 4, g ν σ * u σ) *
          ∑ μ : Fin 4, u μ * covDerivVec4 Γ u du μ ν) =
        ∑ μ : Fin 4, u μ * ∑ σ : Fin 4, ∑ ν : Fin 4, g σ ν * u σ * covDerivVec4 Γ u du μ ν := by
      have h1 : (∑ ν : Fin 4, (∑ σ : Fin 4, g ν σ * u σ) *
            ∑ μ : Fin 4, u μ * covDerivVec4 Γ u du μ ν) =
          ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, g ν σ * u σ * (u μ * covDerivVec4 Γ u du μ ν) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
      have h2 : (∑ ν : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, g ν σ * u σ * (u μ * covDerivVec4 Γ u du μ ν)) =
          ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4, g ν σ * u σ * (u μ * covDerivVec4 Γ u du μ ν) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have h3 : (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4, g ν σ * u σ * (u μ * covDerivVec4 Γ u du μ ν)) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, g ν σ * u σ * (u μ * covDerivVec4 Γ u du μ ν) :=
        Finset.sum_comm
      have h4 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, g ν σ * u σ * (u μ * covDerivVec4 Γ u du μ ν)) =
          ∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4, u μ * (g σ ν * u σ * covDerivVec4 Γ u du μ ν) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by
          rw [hg_sym ν σ]; ring
      have h5 : (∑ μ : Fin 4, u μ * ∑ σ : Fin 4, ∑ ν : Fin 4, g σ ν * u σ * covDerivVec4 Γ u du μ ν) =
          ∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4, u μ * (g σ ν * u σ * covDerivVec4 Γ u du μ ν) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
      rw [h1, h2, h3, h4, h5]
    rw [hre]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [horth_lam μ, mul_zero]
  have hcontract : ∑ ν : Fin 4, uCov4 g u ν * divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν =
      -divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) := by
    simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
    have hterm1 : (∑ ν : Fin 4, uCov4 g u ν * (divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) * u ν)) =
        divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) *
          ∑ ν : Fin 4, ∑ σ : Fin 4, g ν σ * u ν * u σ := by
      unfold uCov4
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
    have hterm2 : (∑ ν : Fin 4, uCov4 g u ν * (ρ * accelCov4 Γ u du ν)) =
        ρ * ∑ ν : Fin 4, uCov4 g u ν * accelCov4 Γ u du ν := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hterm1, hterm2, hnorm, horth_a, mul_zero, add_zero]; ring
  refine ⟨hdecomp, horth_a, hcontract, fun hdiv0 => ?_⟩
  have hdivJ : divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) = 0 := by
    have hs : (∑ ν : Fin 4, uCov4 g u ν * divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν) = 0 :=
      Finset.sum_eq_zero fun ν _ => by rw [hdiv0 ν, mul_zero]
    rw [hcontract] at hs
    linarith
  refine ⟨hdivJ, fun hρ ν => ?_⟩
  have h0 := hdiv0 ν
  rw [hdecomp ν, hdivJ, zero_mul, zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left hρ

private lemma L_EIH_translation_and_noether (G m₁ m₂ : ℝ) (x₁ x₂ v₁ v₂ : Fin 3 → ℝ)
    (hx : x₁ ≠ x₂) :
    (∀ a : Fin 3 → ℝ,
      L_EIH G m₁ m₂ (fun i => x₁ i + a i) (fun i => x₂ i + a i) v₁ v₂ = L_EIH G m₁ m₂ x₁ x₂ v₁ v₂) ∧
    (∀ i : Fin 3,
      HasDerivAt (fun s => L_EIH G m₁ m₂ (update3 x₁ i s) x₂ v₁ v₂)
        (dL_EIH_dr G m₁ m₂ (fun j => x₁ j - x₂ j) v₁ v₂ i) (x₁ i) ∧
      HasDerivAt (fun s => L_EIH G m₁ m₂ x₁ (update3 x₂ i s) v₁ v₂)
        (-dL_EIH_dr G m₁ m₂ (fun j => x₁ j - x₂ j) v₁ v₂ i) (x₂ i)) ∧
    (∀ (x₁t x₂t v₁t v₂t P₁ P₂ : ℝ → Fin 3 → ℝ),
      (∀ t i, HasDerivAt (fun s => P₁ s i) (dL_EIH_dr G m₁ m₂ (fun j => x₁t t j - x₂t t j) (v₁t t) (v₂t t) i) t ∧
              HasDerivAt (fun s => P₂ s i) (-dL_EIH_dr G m₁ m₂ (fun j => x₁t t j - x₂t t j) (v₁t t) (v₂t t) i) t) →
      ∀ t i, P₁ t i + P₂ t i = P₁ 0 i + P₂ 0 i) := by
  have htrans : ∀ a : Fin 3 → ℝ,
      L_EIH G m₁ m₂ (fun i => x₁ i + a i) (fun i => x₂ i + a i) v₁ v₂ =
        L_EIH G m₁ m₂ x₁ x₂ v₁ v₂ := fun a => by
    unfold L_EIH
    have hr : (fun i => (x₁ i + a i) - (x₂ i + a i)) = (fun i => x₁ i - x₂ i) := by
      funext i; ring
    simp only [hr]
  have hr_deriv : ∀ (rVec : Fin 3 → ℝ), rVec ≠ 0 → ∀ i : Fin 3,
      HasDerivAt (fun s =>
        G * m₁ * m₂ / Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s)) +
        (G * m₁ * m₂ / (2 * Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s)))) *
          (3 * (dot3R v₁ v₁ + dot3R v₂ v₂) - 7 * dot3R v₁ v₂ -
            dot3R (update3 rVec i s) v₁ * dot3R (update3 rVec i s) v₂ /
              dot3R (update3 rVec i s) (update3 rVec i s) -
            G * (m₁ + m₂) / Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s))))
        (dL_EIH_dr G m₁ m₂ rVec v₁ v₂ i) (rVec i) := by
    intro rVec hr0 i
    have hr2_pos : 0 < dot3R rVec rVec := dot3R_self_pos_of_ne hr0
    have hr_pos : 0 < Real.sqrt (dot3R rVec rVec) := Real.sqrt_pos.mpr hr2_pos
    have hr2_ne : dot3R rVec rVec ≠ 0 := hr2_pos.ne'
    have hr_ne : Real.sqrt (dot3R rVec rVec) ≠ 0 := hr_pos.ne'
    have hsq : Real.sqrt (dot3R rVec rVec) ^ 2 = dot3R rVec rVec := Real.sq_sqrt hr2_pos.le
    have hcoord : ∀ j : Fin 3, HasDerivAt (fun s => update3 rVec i s j) (if j = i then (1 : ℝ) else 0) (rVec i) := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa [update3] using hasDerivAt_id' (rVec j)
      · simpa [update3, hj] using hasDerivAt_const (rVec i) (rVec j)
    have hq : HasDerivAt (fun s => dot3R (update3 rVec i s) (update3 rVec i s))
        (2 * rVec i) (rVec i) := by
      have hd := hasDerivAt_dot3R hcoord hcoord
      refine hd.congr_deriv ?_
      rw [update3_eq_self]
      unfold dot3R
      fin_cases i <;> simp <;> ring
    have hsqrt : HasDerivAt (fun s => Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s)))
        (rVec i / Real.sqrt (dot3R rVec rVec)) (rVec i) := by
      have hs := hq.sqrt (by rw [update3_eq_self]; exact hr2_ne)
      refine hs.congr_deriv ?_
      rw [update3_eq_self]; field_simp [hr_ne]
    have hinvR : HasDerivAt (fun s => 1 / Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s)))
        (-rVec i / (dot3R rVec rVec * Real.sqrt (dot3R rVec rVec))) (rVec i) := by
      have h := (hasDerivAt_const (rVec i) (1 : ℝ)).fun_div hsqrt (by rw [update3_eq_self]; exact hr_ne)
      refine h.congr_deriv ?_
      rw [update3_eq_self, hsq]; field_simp [hr2_ne, hr_ne]; ring
    have hinvR2 : HasDerivAt (fun s => 1 / dot3R (update3 rVec i s) (update3 rVec i s))
        (-(2 * rVec i) / dot3R rVec rVec ^ 2) (rVec i) := by
      have h := (hasDerivAt_const (rVec i) (1 : ℝ)).fun_div hq (by rw [update3_eq_self]; exact hr2_ne)
      refine h.congr_deriv ?_
      rw [update3_eq_self]; field_simp [hr2_ne]; ring
    have hrv1 : HasDerivAt (fun s => dot3R (update3 rVec i s) v₁) (v₁ i) (rVec i) := by
      have hd := hasDerivAt_dot3R hcoord (fun j => hasDerivAt_const (rVec i) (v₁ j))
      refine hd.congr_deriv ?_
      rw [update3_eq_self]
      unfold dot3R
      fin_cases i <;> simp
    have hrv2 : HasDerivAt (fun s => dot3R (update3 rVec i s) v₂) (v₂ i) (rVec i) := by
      have hd := hasDerivAt_dot3R hcoord (fun j => hasDerivAt_const (rVec i) (v₂ j))
      refine hd.congr_deriv ?_
      rw [update3_eq_self]
      unfold dot3R
      fin_cases i <;> simp
    have hrv12_r2 : HasDerivAt
        (fun s => dot3R (update3 rVec i s) v₁ * dot3R (update3 rVec i s) v₂ /
          dot3R (update3 rVec i s) (update3 rVec i s))
        ((v₁ i * dot3R rVec v₂ + dot3R rVec v₁ * v₂ i) / dot3R rVec rVec -
          2 * dot3R rVec v₁ * dot3R rVec v₂ * rVec i / dot3R rVec rVec ^ 2) (rVec i) := by
      have hm := (hrv1.fun_mul hrv2).fun_div hq (by rw [update3_eq_self]; exact hr2_ne)
      refine hm.congr_deriv ?_
      rw [update3_eq_self]; field_simp [hr2_ne]
    have hterm1 : HasDerivAt (fun s => G * m₁ * m₂ / Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s)))
        (-(G * m₁ * m₂ * rVec i / (dot3R rVec rVec * Real.sqrt (dot3R rVec rVec)))) (rVec i) := by
      have hc := hinvR.const_mul (G * m₁ * m₂)
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by ring) |>.congr_deriv ?_
      ring
    have hbrack : HasDerivAt
        (fun s => 3 * (dot3R v₁ v₁ + dot3R v₂ v₂) - 7 * dot3R v₁ v₂ -
          dot3R (update3 rVec i s) v₁ * dot3R (update3 rVec i s) v₂ /
            dot3R (update3 rVec i s) (update3 rVec i s) -
          G * (m₁ + m₂) / Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s)))
        (-((v₁ i * dot3R rVec v₂ + dot3R rVec v₁ * v₂ i) / dot3R rVec rVec -
            2 * dot3R rVec v₁ * dot3R rVec v₂ * rVec i / dot3R rVec rVec ^ 2) -
          G * (m₁ + m₂) * (-rVec i / (dot3R rVec rVec * Real.sqrt (dot3R rVec rVec)))) (rVec i) := by
      have hG := hinvR.const_mul (G * (m₁ + m₂))
      have hG' : HasDerivAt (fun s => G * (m₁ + m₂) / Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s)))
          (G * (m₁ + m₂) * (-rVec i / (dot3R rVec rVec * Real.sqrt (dot3R rVec rVec)))) (rVec i) :=
        hG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by ring)
      refine (((hasDerivAt_const (rVec i)
          (3 * (dot3R v₁ v₁ + dot3R v₂ v₂) - 7 * dot3R v₁ v₂)).fun_sub hrv12_r2).fun_sub hG').congr_deriv ?_
      ring
    have hpref : HasDerivAt
        (fun s => G * m₁ * m₂ / (2 * Real.sqrt (dot3R (update3 rVec i s) (update3 rVec i s))))
        ((G * m₁ * m₂ / 2) * (-rVec i / (dot3R rVec rVec * Real.sqrt (dot3R rVec rVec)))) (rVec i) := by
      have hc := hinvR.const_mul (G * m₁ * m₂ / 2)
      exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by ring)
    have hterm2 := hpref.fun_mul hbrack
    refine (hterm1.fun_add hterm2).congr_deriv ?_
    dsimp only [dL_EIH_dr]
    rw [update3_eq_self]
    set rn := Real.sqrt (dot3R rVec rVec)
    have hsq_rn : dot3R rVec rVec = rn ^ 2 := hsq.symm
    have hrn_ne : rn ≠ 0 := hr_ne
    rw [hsq_rn]
    field_simp [hrn_ne]
    ring
  have hder : ∀ i : Fin 3,
      HasDerivAt (fun s => L_EIH G m₁ m₂ (update3 x₁ i s) x₂ v₁ v₂)
        (dL_EIH_dr G m₁ m₂ (fun j => x₁ j - x₂ j) v₁ v₂ i) (x₁ i) ∧
      HasDerivAt (fun s => L_EIH G m₁ m₂ x₁ (update3 x₂ i s) v₁ v₂)
        (-dL_EIH_dr G m₁ m₂ (fun j => x₁ j - x₂ j) v₁ v₂ i) (x₂ i) := by
    intro i
    let rVec : Fin 3 → ℝ := fun j => x₁ j - x₂ j
    have hr0 : rVec ≠ 0 := by
      intro hz; apply hx; ext j; exact sub_eq_zero.mp (congrFun hz j)
    have hr_base := hr_deriv rVec hr0 i
    have hfn1 : (fun s => L_EIH G m₁ m₂ (update3 x₁ i s) x₂ v₁ v₂) =
        (fun s => (1 / 2 : ℝ) * m₁ * dot3R v₁ v₁ + (1 / 2 : ℝ) * m₂ * dot3R v₂ v₂ +
          (1 / 8 : ℝ) * (m₁ * dot3R v₁ v₁ ^ 2 + m₂ * dot3R v₂ v₂ ^ 2) +
          (G * m₁ * m₂ / Real.sqrt (dot3R (update3 rVec i (s - x₂ i)) (update3 rVec i (s - x₂ i))) +
          (G * m₁ * m₂ / (2 * Real.sqrt (dot3R (update3 rVec i (s - x₂ i)) (update3 rVec i (s - x₂ i))))) *
            (3 * (dot3R v₁ v₁ + dot3R v₂ v₂) - 7 * dot3R v₁ v₂ -
              dot3R (update3 rVec i (s - x₂ i)) v₁ * dot3R (update3 rVec i (s - x₂ i)) v₂ /
                dot3R (update3 rVec i (s - x₂ i)) (update3 rVec i (s - x₂ i)) -
              G * (m₁ + m₂) / Real.sqrt (dot3R (update3 rVec i (s - x₂ i)) (update3 rVec i (s - x₂ i)))))) := by
      funext s
      have hu : (fun j => update3 x₁ i s j - x₂ j) = update3 rVec i (s - x₂ i) := by
        funext j; by_cases hj : j = i <;> simp [update3, rVec, hj]
      unfold L_EIH; rw [hu]; ring
    have hfn2 : (fun s => L_EIH G m₁ m₂ x₁ (update3 x₂ i s) v₁ v₂) =
        (fun s => (1 / 2 : ℝ) * m₁ * dot3R v₁ v₁ + (1 / 2 : ℝ) * m₂ * dot3R v₂ v₂ +
          (1 / 8 : ℝ) * (m₁ * dot3R v₁ v₁ ^ 2 + m₂ * dot3R v₂ v₂ ^ 2) +
          (G * m₁ * m₂ / Real.sqrt (dot3R (update3 rVec i (x₁ i - s)) (update3 rVec i (x₁ i - s))) +
          (G * m₁ * m₂ / (2 * Real.sqrt (dot3R (update3 rVec i (x₁ i - s)) (update3 rVec i (x₁ i - s))))) *
            (3 * (dot3R v₁ v₁ + dot3R v₂ v₂) - 7 * dot3R v₁ v₂ -
              dot3R (update3 rVec i (x₁ i - s)) v₁ * dot3R (update3 rVec i (x₁ i - s)) v₂ /
                dot3R (update3 rVec i (x₁ i - s)) (update3 rVec i (x₁ i - s)) -
              G * (m₁ + m₂) / Real.sqrt (dot3R (update3 rVec i (x₁ i - s)) (update3 rVec i (x₁ i - s)))))) := by
      funext s
      have hu : (fun j => x₁ j - update3 x₂ i s j) = update3 rVec i (x₁ i - s) := by
        funext j; by_cases hj : j = i <;> simp [update3, rVec, hj]
      unfold L_EIH; rw [hu]; ring
    let kin : ℝ := (1 / 2 : ℝ) * m₁ * dot3R v₁ v₁ + (1 / 2 : ℝ) * m₂ * dot3R v₂ v₂ +
      (1 / 8 : ℝ) * (m₁ * dot3R v₁ v₁ ^ 2 + m₂ * dot3R v₂ v₂ ^ 2)
    refine ⟨?_, ?_⟩
    · rw [hfn1]
      have hs1 : HasDerivAt (fun s => s - x₂ i) 1 (x₁ i) := (hasDerivAt_id' (x₁ i)).sub_const (x₂ i)
      have hc := hr_base.comp (x₁ i) hs1
      simpa using (hasDerivAt_const (x₁ i) kin).fun_add hc
    · rw [hfn2]
      have hs2 : HasDerivAt (fun s => x₁ i - s) (-1) (x₂ i) :=
        ((hasDerivAt_id' (x₂ i)).const_sub (x₁ i)).congr_deriv (by ring)
      have hc := hr_base.comp (x₂ i) hs2
      simpa [mul_neg, mul_one] using (hasDerivAt_const (x₂ i) kin).fun_add hc
  refine ⟨htrans, hder, fun x₁t x₂t v₁t v₂t P₁ P₂ hEL t i => ?_⟩
  have hzero : ∀ s, HasDerivAt (fun τ => P₁ τ i + P₂ τ i) 0 s := fun s => by
    have h := (hEL s i).1.fun_add (hEL s i).2
    simpa [add_neg_cancel] using h
  exact const_all_of_hasDerivAt_zero hzero t 0

private lemma L_EIH_test_mass_iso_match (G m₂ : ℝ) (x₁ x₂ v₁ : Fin 3 → ℝ)
    (U vsq : ℝ) :
    (∀ m₁ : ℝ, m₁ ≠ 0 → L_EIH G m₁ m₂ x₁ x₂ v₁ 0 / m₁ = L_EIH_div_m1 G m₁ m₂ x₁ x₂ v₁ 0) ∧
    (L_EIH_div_m1 G 0 m₂ x₁ x₂ v₁ 0 =
      let U_loc := G * m₂ / rNorm3 (fun i => x₁ i - x₂ i)
      let v1sq := dot3R v₁ v₁
      (1 / 2 : ℝ) * v1sq + U_loc + (1 / 8 : ℝ) * v1sq ^ 2 +
        (3 / 2 : ℝ) * U_loc * v1sq - (1 / 2 : ℝ) * U_loc ^ 2) ∧
    L_iso_test 0 0 = 0 ∧
    HasDerivAt (fun ε => L_iso_test (ε * U) (ε * vsq)) ((1 / 2 : ℝ) * vsq + U) 0 ∧
    deriv^[2] (fun ε => L_iso_test (ε * U) (ε * vsq)) 0 =
      2 * ((1 / 8 : ℝ) * vsq ^ 2 + (3 / 2 : ℝ) * U * vsq - (1 / 2 : ℝ) * U ^ 2) := by
  have hdiv : ∀ m₁ : ℝ, m₁ ≠ 0 →
      L_EIH G m₁ m₂ x₁ x₂ v₁ 0 / m₁ = L_EIH_div_m1 G m₁ m₂ x₁ x₂ v₁ 0 := by
    intro m₁ hm1
    unfold L_EIH L_EIH_div_m1
    simp only [dot3R, Fin.sum_univ_three, Pi.zero_apply, mul_zero, add_zero,
      zero_pow (by norm_num : 2 ≠ 0)]
    field_simp [hm1]
  have hlim0 : L_EIH_div_m1 G 0 m₂ x₁ x₂ v₁ 0 =
      let U_loc := G * m₂ / rNorm3 (fun i => x₁ i - x₂ i)
      let v1sq := dot3R v₁ v₁
      (1 / 2 : ℝ) * v1sq + U_loc + (1 / 8 : ℝ) * v1sq ^ 2 +
        (3 / 2 : ℝ) * U_loc * v1sq - (1 / 2 : ℝ) * U_loc ^ 2 := by
    have hdot0 : dot3R (0 : Fin 3 → ℝ) 0 = 0 := by unfold dot3R; simp
    have hdotr0 : ∀ u : Fin 3 → ℝ, dot3R u 0 = 0 := fun u => by unfold dot3R; simp
    unfold L_EIH_div_m1 rNorm3
    simp [hdot0, hdotr0]
    ring
  have hiso0 : L_iso_test 0 0 = 0 := by
    unfold L_iso_test SchwarzschildAndEinstein.g00IsoU SchwarzschildAndEinstein.gijIsoU
      SchwarzschildAndEinstein.lapseIsoU SchwarzschildAndEinstein.rulerIsoU
      SchwarzschildAndEinstein.chiE1 SchwarzschildAndEinstein.psiE1
      SchwarzschildAndEinstein.alphaE1 SchwarzschildAndEinstein.omegaE1
    norm_num
  let arg : ℝ → ℝ := fun ε => -SchwarzschildAndEinstein.g00IsoU (ε * U) -
      SchwarzschildAndEinstein.gijIsoU (ε * U) * (ε * vsq)
  let arg' : ℝ → ℝ := fun ε => -SchwarzschildAndEinstein.g00IsoU' (ε * U) * U -
      (SchwarzschildAndEinstein.gijIsoU' (ε * U) * U * (ε * vsq) +
        SchwarzschildAndEinstein.gijIsoU (ε * U) * vsq)
  let arg'' : ℝ → ℝ := fun ε => -SchwarzschildAndEinstein.g00IsoU'' (ε * U) * U ^ 2 -
      (2 * (SchwarzschildAndEinstein.gijIsoU' (ε * U) * U) * vsq +
        6 * (1 + ε * U / 2) ^ 2 * (1 / 2 : ℝ) * U ^ 2 * (ε * vsq))
  have hv0 := SchwarzschildAndEinstein.PostNewtonianParameters_EddingtonRobertson_WillNordtvedt_And_BoostedFlow.1.1
  have hP3 := SchwarzschildAndEinstein.PostNewtonianParameters_EddingtonRobertson_WillNordtvedt_And_BoostedFlow.1.2.1
  have harg_d : ∀ ε : ℝ, 1 + ε * U / 2 ≠ 0 → 0 < arg ε →
      HasDerivAt arg (arg' ε) ε ∧ HasDerivAt arg' (arg'' ε) ε ∧
      HasDerivAt (fun t => L_iso_test (t * U) (t * vsq)) (-arg' ε / (2 * Real.sqrt (arg ε))) ε := by
    intro ε hden hpos
    have hε := hP3 (ε * U) hden
    have hid : HasDerivAt (fun t : ℝ => t) 1 ε := hasDerivAt_id' ε
    have hsc : HasDerivAt (fun t => t * U) U ε := by simpa using hid.mul_const U
    have hg00 : HasDerivAt (fun t => SchwarzschildAndEinstein.g00IsoU (t * U))
        (SchwarzschildAndEinstein.g00IsoU' (ε * U) * U) ε :=
      (hε.1.comp ε hsc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hg00' : HasDerivAt (fun t => SchwarzschildAndEinstein.g00IsoU' (t * U))
        (SchwarzschildAndEinstein.g00IsoU'' (ε * U) * U) ε :=
      (hε.2.1.comp ε hsc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hgij : HasDerivAt (fun t => SchwarzschildAndEinstein.gijIsoU (t * U))
        (SchwarzschildAndEinstein.gijIsoU' (ε * U) * U) ε :=
      (hε.2.2.1.comp ε hsc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hgij' : HasDerivAt (fun t => SchwarzschildAndEinstein.gijIsoU' (t * U))
        (6 * (1 + ε * U / 2) ^ 2 * (1 / 2 : ℝ) * U) ε := by
      have hb : HasDerivAt (fun t => 1 + t * U / 2) (U / 2) ε := by
        have h1 := ((hid.mul_const U).div_const 2).const_add 1
        refine h1.congr_deriv ?_; ring
      have hp3 := (hb.fun_pow 3).const_mul 2
      refine hp3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        unfold SchwarzschildAndEinstein.gijIsoU'; ring) |>.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring
    have hv : HasDerivAt (fun t => t * vsq) vsq ε := by simpa using hid.mul_const vsq
    have ha1 : HasDerivAt arg (arg' ε) ε := by
      dsimp only [arg]
      have hd := hg00.fun_neg.fun_sub (hgij.fun_mul hv)
      refine hd.congr_deriv ?_
      dsimp only [arg']; ring
    have ha2 : HasDerivAt arg' (arg'' ε) ε := by
      dsimp only [arg']
      have h1 := hg00'.fun_neg.mul_const U
      have h2 := ((hgij'.mul_const U).fun_mul hv).fun_add (hgij.mul_const vsq)
      refine (h1.fun_sub h2).congr_deriv ?_
      dsimp only [arg'']; ring
    have hL : HasDerivAt (fun t => L_iso_test (t * U) (t * vsq))
        (-arg' ε / (2 * Real.sqrt (arg ε))) ε := by
      have hs := (ha1.sqrt hpos.ne').const_sub 1
      refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl) |>.congr_deriv ?_
      ring
    exact ⟨ha1, ha2, hL⟩
  have harg0 : arg 0 = 1 := by
    dsimp only [arg]; simp [zero_mul, hv0.1, hv0.2.2.2.1]
  have harg'0 : arg' 0 = -2 * U - vsq := by
    dsimp only [arg']; simp [zero_mul, hv0.2.1, hv0.2.2.2.1]
  have harg''0 : arg'' 0 = 4 * U ^ 2 - 4 * U * vsq := by
    dsimp only [arg'']; simp only [zero_mul, mul_zero, add_zero, hv0.2.2.1, hv0.2.2.2.2.1]; ring
  have hden0 : (1 + (0 : ℝ) * U / 2) ≠ 0 := by norm_num
  have hpos0 : 0 < arg 0 := by rw [harg0]; norm_num
  have hL0 := (harg_d 0 hden0 hpos0).2.2
  have hL1 : HasDerivAt (fun ε => L_iso_test (ε * U) (ε * vsq)) ((1 / 2 : ℝ) * vsq + U) 0 := by
    refine hL0.congr_deriv ?_
    rw [harg0, harg'0, Real.sqrt_one]; ring
  have hcont_den : Continuous (fun ε : ℝ => 1 + ε * U / 2) :=
    continuous_const.add ((continuous_id.mul continuous_const).div_const 2)
  have hcont_arg : ContinuousAt arg 0 := (harg_d 0 hden0 hpos0).1.continuousAt
  have hnhds : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 + ε * U / 2 ≠ 0 ∧ 0 < arg ε := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 + ε * U / 2 ≠ 0 :=
      (hcont_den.continuousAt (x := 0)).eventually_ne hden0
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < arg ε :=
      hcont_arg.tendsto.eventually (lt_mem_nhds hpos0)
    exact h1.and h2
  have hev : deriv (fun t => L_iso_test (t * U) (t * vsq)) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε => -arg' ε / (2 * Real.sqrt (arg ε))) := by
    filter_upwards [hnhds] with ε ⟨hd, hp⟩
    exact (harg_d ε hd hp).2.2.deriv
  have hd_rhs : HasDerivAt (fun ε => -arg' ε / (2 * Real.sqrt (arg ε)))
      (2 * ((1 / 8 : ℝ) * vsq ^ 2 + (3 / 2 : ℝ) * U * vsq - (1 / 2 : ℝ) * U ^ 2)) 0 := by
    have hd0 := harg_d 0 hden0 hpos0
    have hsq_d := hd0.1.sqrt hpos0.ne'
    have hq := hd0.2.1.fun_neg.fun_div (hsq_d.const_mul 2) (by rw [harg0, Real.sqrt_one]; norm_num)
    refine hq.congr_deriv ?_
    rw [harg0, harg'0, harg''0, Real.sqrt_one]
    ring
  have hd2 : deriv^[2] (fun ε => L_iso_test (ε * U) (ε * vsq)) 0 =
      2 * ((1 / 8 : ℝ) * vsq ^ 2 + (3 / 2 : ℝ) * U * vsq - (1 / 2 : ℝ) * U ^ 2) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
      Filter.EventuallyEq.deriv_eq hev, hd_rhs.deriv]
  exact ⟨hdiv, hlim0, hiso0, hL1, hd2⟩

private lemma L_EIH_COM_and_Binet (G m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0)
    (r v : Fin 3 → ℝ) (hr : r ≠ 0) :
    let M := m₁ + m₂
    let μ := m₁ * m₂ / M
    let ν := m₁ * m₂ / M ^ 2
    L_EIH G m₁ m₂ ((m₂ / M) • r) ((-(m₁ / M)) • r) ((m₂ / M) • v) ((-(m₁ / M)) • v) =
      μ * L_COM_norm G M ν r v := by
  intro M μ ν
  have hr2_pos : 0 < dot3R r r := dot3R_self_pos_of_ne hr
  have hr2_ne : dot3R r r ≠ 0 := hr2_pos.ne'
  have hsqrt_ne : Real.sqrt (dot3R r r) ≠ 0 := (Real.sqrt_pos.mpr hr2_pos).ne'
  have hr_sub : (fun i => (m₂ / M) * r i - -(m₁ / M) * r i) = r := by
    funext i; dsimp only [M]; field_simp [hm]; ring
  have hdot_smul_l : ∀ a : ℝ, ∀ u w : Fin 3 → ℝ, dot3R (a • u) w = a * dot3R u w := by
    intro a u w; unfold dot3R; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hdot_smul_r : ∀ b : ℝ, ∀ u w : Fin 3 → ℝ, dot3R u (b • w) = b * dot3R u w := by
    intro b u w; unfold dot3R; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  unfold L_EIH L_COM_norm
  simp only [hdot_smul_l, hdot_smul_r]
  simp only [Pi.smul_apply, smul_eq_mul, hr_sub]
  dsimp only [M, μ, ν]
  field_simp [hm, hr2_ne, hsqrt_ne]
  ring

private lemma binet_1PN_from_E_h_hasDerivAt (G M ν u u' h E : ℝ) (hh : h ≠ 0)
    (h0PN : h ^ 2 * (u' ^ 2 + u ^ 2) = 2 * E + 2 * G * M * u) :
    let X0' := -h * ((1 / 2 : ℝ) * (1 - 3 * ν) * h ^ 2 * (u' ^ 2 + u ^ 2) + (3 + ν) * G * M * u)
    ∀ X_fn : ℝ → ℝ, X_fn 0 = h → HasDerivAt X_fn X0' 0 →
      HasDerivAt (fun eps => h_COM_1PN G M ν u u' (X_fn eps) eps) 0 0 ∧
      HasDerivAt (fun eps => E_COM_1PN G M ν u u' (X_fn eps) eps)
        (-(1 / 2 : ℝ) * (((1 - 3 * ν) * E ^ 2 + (8 - 6 * ν) * G * M * E * u +
          (6 - 3 * ν) * (G * M) ^ 2 * u ^ 2) + ν * G * M * h ^ 2 * u ^ 3)) 0 ∧
      (∀ eps : ℝ, binetFirstIntegral_EIH E h G M ν eps u u' = 0 →
        h ^ 2 * (u' ^ 2 + u ^ 2) =
          2 * E + 2 * G * M * u + eps * (((1 - 3 * ν) * E ^ 2 + (8 - 6 * ν) * G * M * E * u +
            (6 - 3 * ν) * (G * M) ^ 2 * u ^ 2) + ν * G * M * h ^ 2 * u ^ 3)) := by
  intro X0' X_fn hX0 hX
  have hid : HasDerivAt (fun eps : ℝ => eps) 1 0 := hasDerivAt_id' 0
  have hh_d : HasDerivAt (fun eps => h_COM_1PN G M ν u u' (X_fn eps) eps) 0 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      (hid.mul_const ((1 / 2 : ℝ) * (1 - 3 * ν) * X_fn 0 ^ 2 * (u' ^ 2 + u ^ 2) + (3 + ν) * G * M * u))
    have hinner : HasDerivAt (fun eps => 1 + eps * ((1 / 2 : ℝ) * (1 - 3 * ν) * X_fn eps ^ 2 *
        (u' ^ 2 + u ^ 2) + (3 + ν) * G * M * u))
        ((1 / 2 : ℝ) * (1 - 3 * ν) * h ^ 2 * (u' ^ 2 + u ^ 2) + (3 + ν) * G * M * u) 0 := by
      have ha : HasDerivAt (fun eps => (1 / 2 : ℝ) * (1 - 3 * ν) * X_fn eps ^ 2 *
          (u' ^ 2 + u ^ 2) + (3 + ν) * G * M * u)
          ((1 / 2 : ℝ) * (1 - 3 * ν) * (2 * X_fn 0 * X0') * (u' ^ 2 + u ^ 2)) 0 := by
        have hp := (hX.fun_pow 2).const_mul ((1 / 2 : ℝ) * (1 - 3 * ν))
        have hq := (hp.mul_const (u' ^ 2 + u ^ 2)).add_const ((3 + ν) * G * M * u)
        refine hq.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      have hprod := (hid.fun_mul ha).const_add 1
      refine hprod.congr_deriv ?_; rw [hX0]; ring
    have hfull := hX.fun_mul hinner
    refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun eps => rfl) |>.congr_deriv ?_
    rw [hX0]; dsimp only [X0']; ring
  have hE_d : HasDerivAt (fun eps => E_COM_1PN G M ν u u' (X_fn eps) eps)
      (-(1 / 2 : ℝ) * (((1 - 3 * ν) * E ^ 2 + (8 - 6 * ν) * G * M * E * u +
        (6 - 3 * ν) * (G * M) ^ 2 * u ^ 2) + ν * G * M * h ^ 2 * u ^ 3)) 0 := by
    have hX2 : HasDerivAt (fun eps => X_fn eps ^ 2) (2 * h * X0') 0 := by
      have hp := hX.fun_pow 2
      refine hp.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hX0]
    have ht1 : HasDerivAt (fun eps => (1 / 2 : ℝ) * X_fn eps ^ 2 * (u' ^ 2 + u ^ 2) - G * M * u)
        (h * X0' * (u' ^ 2 + u ^ 2)) 0 := by
      have h := ((hX2.const_mul (1 / 2 : ℝ)).mul_const (u' ^ 2 + u ^ 2)).sub_const (G * M * u)
      refine h.congr_deriv ?_; ring
    have hc : HasDerivAt (fun eps => (3 / 8 : ℝ) * (1 - 3 * ν) * (X_fn eps ^ 2 * (u' ^ 2 + u ^ 2)) ^ 2 +
        (1 / 2 : ℝ) * G * M * u * ((3 + ν) * X_fn eps ^ 2 * (u' ^ 2 + u ^ 2) +
          ν * X_fn eps ^ 2 * u' ^ 2 + G * M * u))
        (2 * ((3 / 8 : ℝ) * (1 - 3 * ν) * (h ^ 2 * (u' ^ 2 + u ^ 2)) * (2 * h * X0' * (u' ^ 2 + u ^ 2))) +
          (1 / 2 : ℝ) * G * M * u * ((3 + ν) * (2 * h * X0') * (u' ^ 2 + u ^ 2) +
            ν * (2 * h * X0') * u' ^ 2)) 0 := by
      have h1 := ((hX2.mul_const (u' ^ 2 + u ^ 2)).fun_pow 2).const_mul ((3 / 8 : ℝ) * (1 - 3 * ν))
      have h2 := (((hX2.const_mul (3 + ν)).mul_const (u' ^ 2 + u ^ 2)).fun_add
        ((hX2.const_mul ν).mul_const (u' ^ 2))).add_const (G * M * u)
      have h2' := h2.const_mul ((1 / 2 : ℝ) * G * M * u)
      refine (h1.fun_add h2').congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hX0]; ring
    have hprod := hid.fun_mul hc
    refine (ht1.fun_add hprod).congr_of_eventuallyEq (Filter.Eventually.of_forall fun eps => rfl)
      |>.congr_deriv ?_
    simp [hX0]
    have hE_eq : E = (1 / 2 : ℝ) * h ^ 2 * (u' ^ 2 + u ^ 2) - G * M * u := by
      linear_combination -(1 / 2 : ℝ) * h0PN
    rw [hE_eq]
    dsimp only [X0']
    ring
  refine ⟨hh_d, hE_d, fun eps hbin => ?_⟩
  have hgoal : h ^ 2 * (u' ^ 2 + u ^ 2) -
      (2 * E + 2 * G * M * u + eps * (((1 - 3 * ν) * E ^ 2 + (8 - 6 * ν) * G * M * E * u +
        (6 - 3 * ν) * (G * M) ^ 2 * u ^ 2) + ν * G * M * h ^ 2 * u ^ 3)) =
      h ^ 2 * binetFirstIntegral_EIH E h G M ν eps u u' := by
    unfold binetFirstIntegral_EIH
    field_simp [hh]
    ring
  rw [hbin, mul_zero] at hgoal
  exact sub_eq_zero.mp hgoal

private lemma binetFirstIntegral_EIH_phi_hasDerivAt
    {u u' u'' : ℝ → ℝ} (E h G M ν eps φ : ℝ)
    (hu : HasDerivAt u (u' φ) φ) (hu' : HasDerivAt u' (u'' φ) φ) :
    HasDerivAt (fun ψ => binetFirstIntegral_EIH E h G M ν eps (u ψ) (u' ψ))
      (2 * u' φ * (u'' φ + (1 - (6 - 3 * ν) * eps * (G * M / h) ^ 2) * u φ -
        (G * M / h ^ 2) * (1 + (4 - 3 * ν) * eps * E) -
        (3 / 2 : ℝ) * ν * eps * G * M * u φ ^ 2)) φ := by
  have hu'2 : HasDerivAt (fun ψ => u' ψ ^ 2) (2 * u' φ * u'' φ) φ := by
    have hd := hu'.fun_pow 2
    refine hd.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hu2 : HasDerivAt (fun ψ => u ψ ^ 2) (2 * u φ * u' φ) φ := by
    have hd := hu.fun_pow 2
    refine hd.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hu3 : HasDerivAt (fun ψ => u ψ ^ 3) (3 * u φ ^ 2 * u' φ) φ := by
    have hd := hu.fun_pow 3
    refine hd.congr_deriv ?_; simp only [Nat.cast_ofNat]
  have hl1 : HasDerivAt (fun ψ => 2 * E / h ^ 2 + 2 * G * M * u ψ / h ^ 2)
      (2 * G * M * u' φ / h ^ 2) φ := by
    have hd := ((hu.const_mul (2 * G * M)).div_const (h ^ 2)).const_add (2 * E / h ^ 2)
    refine hd.congr_deriv ?_; ring
  have hl2 : HasDerivAt (fun ψ => eps * (((1 - 3 * ν) * E ^ 2 +
      (8 - 6 * ν) * G * M * E * u ψ + (6 - 3 * ν) * (G * M) ^ 2 * u ψ ^ 2) / h ^ 2 +
      ν * G * M * u ψ ^ 3))
      (eps * (((8 - 6 * ν) * G * M * E * u' φ +
        (6 - 3 * ν) * (G * M) ^ 2 * (2 * u φ * u' φ)) / h ^ 2 +
        ν * G * M * (3 * u φ ^ 2 * u' φ))) φ := by
    have ha := ((hu.const_mul ((8 - 6 * ν) * G * M * E)).const_add ((1 - 3 * ν) * E ^ 2)).fun_add
      (hu2.const_mul ((6 - 3 * ν) * (G * M) ^ 2))
    have hb := (ha.div_const (h ^ 2)).fun_add (hu3.const_mul (ν * G * M))
    exact hb.const_mul eps
  refine (((hu'2.fun_add hu2).fun_sub hl1).fun_sub hl2).congr_deriv ?_
  ring

private lemma uEIH_phi_and_secular_iff (p e eps_p ν k φ : ℝ) (hp : p ≠ 0) :
    (HasDerivAt (fun ψ => uEIH p e eps_p ν k ψ) (uEIH' p e eps_p ν k φ) φ ∧
     HasDerivAt (fun ψ => uEIH' p e eps_p ν k ψ) (uEIH'' p e eps_p ν k φ) φ) ∧
    binetResidualEIH p e 0 ν k φ = 0 ∧
    HasDerivAt (fun ε => binetResidualEIH p e ε ν k φ) (2 * (k - 3) * (e / p) * Real.cos φ) 0 := by
  have hid : HasDerivAt (fun ψ : ℝ => ψ) 1 φ := hasDerivAt_id' φ
  have h1 : HasDerivAt (fun ψ => (1 - k * eps_p) * ψ) (1 - k * eps_p) φ := by
    simpa using hid.const_mul (1 - k * eps_p)
  have h2 : HasDerivAt (fun ψ => 2 * ψ) 2 φ := by
    simpa using hid.const_mul 2
  have hphi_u : HasDerivAt (fun ψ => uEIH p e eps_p ν k ψ) (uEIH' p e eps_p ν k φ) φ := by
    have ha := ((h1.cos.const_mul e).const_add 1).const_mul (1 / p)
    have hb := ((h2.cos.const_mul ((1 / 4 : ℝ) * ν * e ^ 2)).const_sub
      (6 - (3 / 2 : ℝ) * ν + (3 / 4 : ℝ) * ν * e ^ 2)).const_mul (eps_p / p)
    refine (ha.fun_add hb).congr_deriv ?_
    unfold uEIH'; ring
  have hphi_u' : HasDerivAt (fun ψ => uEIH' p e eps_p ν k ψ) (uEIH'' p e eps_p ν k φ) φ := by
    have ha := h1.sin.const_mul (-(e * (1 - k * eps_p) / p))
    have hb := h2.sin.const_mul ((1 / 2 : ℝ) * eps_p * ν * e ^ 2 / p)
    refine (ha.fun_add hb).congr_deriv ?_
    unfold uEIH''; ring
  have hres0 : binetResidualEIH p e 0 ν k φ = 0 := by
    simp [binetResidualEIH, uEIH, uEIH'']; ring
  have hid0 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id' 0
  have harg0 : HasDerivAt (fun ε => (1 - k * ε) * φ) (-k * φ) 0 := by
    have h := ((hid0.const_mul k).const_sub 1).mul_const φ
    refine h.congr_deriv ?_; ring
  have hcos0 : HasDerivAt (fun ε => Real.cos ((1 - k * ε) * φ)) (Real.sin φ * (k * φ)) 0 := by
    have h := harg0.cos
    refine h.congr_deriv ?_; simp
  have hsq_lin : HasDerivAt (fun ε => (1 - k * ε) ^ 2) (-2 * k) (0 : ℝ) := by
    have h := ((hid0.const_mul k).const_sub 1).fun_pow 2
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  let c_corr : ℝ := (6 - (3 / 2 : ℝ) * ν + (3 / 4 : ℝ) * ν * e ^ 2) -
    (1 / 4 : ℝ) * ν * e ^ 2 * Real.cos (2 * φ)
  have hu_eps : HasDerivAt (fun ε => uEIH p e ε ν k φ)
      ((e / p) * Real.sin φ * (k * φ) + c_corr / p) 0 := by
    have ha := ((hcos0.const_mul e).const_add 1).const_mul (1 / p)
    have hb : HasDerivAt (fun ε => (ε / p) * c_corr) (c_corr / p) 0 := by
      have h := (hid0.div_const p).mul_const c_corr
      refine h.congr_deriv ?_; ring
    refine (ha.fun_add hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by
      unfold uEIH; dsimp only [c_corr]) |>.congr_deriv ?_
    ring
  have hu''_eps : HasDerivAt (fun ε => uEIH'' p e ε ν k φ)
      (-((-(2 * k * e / p) * Real.cos φ + (e / p) * Real.sin φ * (k * φ))) +
        (ν * e ^ 2 / p) * Real.cos (2 * φ)) 0 := by
    have hc_prod : HasDerivAt (fun ε => (e * (1 - k * ε) ^ 2 / p) * Real.cos ((1 - k * ε) * φ))
        ((-(2 * k * e / p) * Real.cos φ) + (e / p) * Real.sin φ * (k * φ)) 0 := by
      have h := (((hsq_lin.const_mul e).div_const p).fun_mul hcos0)
      refine h.congr_deriv ?_; simp; ring
    have hb2 : HasDerivAt (fun ε => (ε * ν * e ^ 2 / p) * Real.cos (2 * φ))
        ((ν * e ^ 2 / p) * Real.cos (2 * φ)) (0 : ℝ) := by
      have h := (((hid0.mul_const ν).mul_const (e ^ 2)).div_const p).mul_const (Real.cos (2 * φ))
      refine h.congr_deriv ?_; ring
    refine (hc_prod.fun_neg.fun_add hb2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => by unfold uEIH''; ring) |>.congr_deriv ?_
    ring
  have hlin_u : HasDerivAt (fun ε => (1 - (6 - 3 * ν) * ε) * uEIH p e ε ν k φ)
      (-(6 - 3 * ν) * uEIH p e 0 ν k φ + ((e / p) * Real.sin φ * (k * φ) + c_corr / p)) 0 := by
    have h1 := ((hid0.const_mul (6 - 3 * ν)).const_sub 1)
    have hm := h1.fun_mul hu_eps
    refine hm.congr_deriv ?_
    simp [uEIH]
  have hnl_u : HasDerivAt (fun ε => (3 / 2 : ℝ) * ν * p * ε * uEIH p e ε ν k φ ^ 2)
      ((3 / 2 : ℝ) * ν * p * uEIH p e 0 ν k φ ^ 2) (0 : ℝ) := by
    have h1 : HasDerivAt (fun ε => (3 / 2 : ℝ) * ν * p * ε) ((3 / 2 : ℝ) * ν * p) (0 : ℝ) := by
      simpa using hid0.const_mul ((3 / 2 : ℝ) * ν * p)
    have hm := h1.fun_mul (hu_eps.fun_pow 2)
    refine hm.congr_deriv ?_; simp
  have hcos2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := by
    rw [two_mul, Real.cos_add, ← sq, ← sq]
    linarith [Real.sin_sq_add_cos_sq φ]
  refine ⟨⟨hphi_u, hphi_u'⟩, hres0, ?_⟩
  refine (((hu''_eps.fun_add hlin_u).fun_sub (hasDerivAt_const 0 (1 / p))).fun_sub hnl_u).congr_deriv ?_
  simp only [uEIH, mul_zero, sub_zero, one_mul, zero_mul, zero_div, add_zero]
  dsimp only [c_corr]
  rw [hcos2]
  field_simp [hp]
  ring


/-! ## §4. Fresnel's Drag: Gordon Metric, `L1Boost4` Gravitomagnetic Drag, & Unitary Walk (`CRY-072`) -/

/-- Optical Gordon metric `g_opt = eta4 + (1 - 1 / n^2) u u^T`. -/
noncomputable def gGordon (n : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  SpecialRelativity.eta4 + (1 - 1 / n ^ 2) • Matrix.vecMulVec u u

/-- Covariant medium `4`-velocity `u_mu = gamma(v) * (-1, v, 0, 0)`. -/
noncomputable def uMedium4 (v : ℝ) : Fin 4 → ℝ :=
  SpecialRelativity.gamma v • ![-1, v, 0, 0]

/-- Exact forward null velocity `c_+(U, w)` of `L1Boost4(w)^T * gStaticPPN4(1, U) * L1Boost4(w)`. -/
noncomputable def cPlusBoostedPPN (U w : ℝ) : ℝ :=
  (4 * U * w + (1 - w ^ 2) * Real.sqrt (1 - 4 * U ^ 2)) /
    (1 + 2 * U - (1 - 2 * U) * w ^ 2)

/-- Moving-medium Householder unit vector `uFresnel(n, v)` (`|v| < 1/n, n >= 1`). -/
noncomputable def uFresnel (n v : ℝ) : Fin 3 → ℝ :=
  let den := n ^ 2 - v ^ 2
  ![ Real.sqrt ((n ^ 2 - 1) * (1 - v) ^ 2 / (2 * den)),
    -Real.sqrt ((1 - n ^ 2 * v ^ 2) / den),
    -Real.sqrt ((n ^ 2 - 1) * (1 + v) ^ 2 / (2 * den)) ]

/-- Symmetric real orthogonal `3 x 3` Fresnel walk coin `I_3 - 2 u u^T`. -/
noncomputable def coinFresnel (n v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec (uFresnel n v) (uFresnel n v)

/-- Complexified Fresnel walk coin. -/
noncomputable def coinFresnelC (n v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (coinFresnel n v).map Complex.ofReal

/-- `3`-state unitary moving-medium walk `U_walk3_Fresnel n v k = shiftDiag3 k * coinFresnelC n v`. -/
noncomputable def U_walk3_Fresnel (n v k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  HorizonInversionAndLatticeTurnaround.shiftDiag3 k * coinFresnelC n v

/-- Real dispersion function `2 cos(3E/2) - 2 Re(c2(k) e^{i E/2})` whose roots match `det = 0`. -/
noncomputable def fresnelDispReal (n v k E : ℝ) : ℝ :=
  let den := n ^ 2 - v ^ 2
  let a_p := (n ^ 2 - 1) * (1 - v) ^ 2 / (2 * den)
  let a_0 := (1 - n ^ 2 * v ^ 2) / den
  let a_m := (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * den)
  2 * Real.cos (3 * E / 2) - 2 * ((1 - 2 * a_0) * Real.cos (E / 2) +
    (1 - 2 * a_p) * Real.cos (k + E / 2) + (1 - 2 * a_m) * Real.cos (-k + E / 2))

private lemma velAdd_fresnel_deriv_and_gordon {n v : ℝ} (hn : n ≠ 0) (hv : |v| < 1)
    (hvn : 1 + v / n ≠ 0) :
    HasDerivAt (fun x => SpecialRelativity.velAdd (1 / n) x) (1 - 1 / n ^ 2) 0 ∧
    SpecialRelativity.velAdd (1 / n) v - (1 / n + (1 - 1 / n ^ 2) * v) =
      -(v ^ 2 * (n ^ 2 - 1) / (n ^ 2 * (n + v))) ∧
    ((![(1 : ℝ), SpecialRelativity.velAdd (1 / n) v, 0, 0]) ⬝ᵥ
      (gGordon n (uMedium4 v) *ᵥ ![(1 : ℝ), SpecialRelativity.velAdd (1 / n) v, 0, 0])) = 0 := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 0 := hasDerivAt_id' 0
  have hnum : HasDerivAt (fun x : ℝ => 1 / n + x) 1 0 := (hid.const_add (1 / n))
  have hden : HasDerivAt (fun x : ℝ => 1 + (1 / n) * x) (1 / n) 0 := by
    simpa using (hid.const_mul (1 / n)).const_add 1
  have hder : HasDerivAt (fun x => SpecialRelativity.velAdd (1 / n) x) (1 - 1 / n ^ 2) 0 := by
    have hq := hnum.fun_div hden (by norm_num)
    refine hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl) |>.congr_deriv ?_
    ring
  have hv_sq : v ^ 2 < 1 := by rw [abs_lt] at hv; nlinarith
  have h1v_pos : 0 < 1 - v ^ 2 := sub_pos.mpr hv_sq
  have hgam2 : SpecialRelativity.gamma v ^ 2 = 1 / (1 - v ^ 2) := by
    unfold SpecialRelativity.gamma
    rw [div_pow, one_pow, Real.sq_sqrt h1v_pos.le]
  have hnv : n + v ≠ 0 := by
    intro h
    apply hvn
    field_simp [hn]; linarith
  have hrem : SpecialRelativity.velAdd (1 / n) v - (1 / n + (1 - 1 / n ^ 2) * v) =
      -(v ^ 2 * (n ^ 2 - 1) / (n ^ 2 * (n + v))) := by
    unfold SpecialRelativity.velAdd
    field_simp [hn, hvn, hnv]
    ring
  have hgord : (![(1 : ℝ), SpecialRelativity.velAdd (1 / n) v, 0, 0]) ⬝ᵥ
      (gGordon n (uMedium4 v) *ᵥ ![(1 : ℝ), SpecialRelativity.velAdd (1 / n) v, 0, 0]) = 0 := by
    have hquad_g : ∀ w : ℝ, (![(1 : ℝ), w, 0, 0]) ⬝ᵥ
        (gGordon n (uMedium4 v) *ᵥ ![(1 : ℝ), w, 0, 0]) =
        (-1 + w ^ 2) + (1 - 1 / n ^ 2) * SpecialRelativity.gamma v ^ 2 * (1 - v * w) ^ 2 := fun w => by
      simp [gGordon, uMedium4, SpecialRelativity.eta4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    rw [hquad_g, hgam2]
    unfold SpecialRelativity.velAdd
    field_simp [hn, hvn, h1v_pos.ne']
    ring
  exact ⟨hder, hrem, hgord⟩

private lemma boosted_ppn_null_exact_and_deriv {U : ℝ} (hU0 : 0 ≤ U) (hU_lt : U < 1 / 2) :
    (∀ w : ℝ, |w| < 1 →
      0 < 1 + 2 * U - (1 - 2 * U) * w ^ 2 ∧
      (![(1 : ℝ), cPlusBoostedPPN U w, 0, 0]) ⬝ᵥ
        (((SchwarzschildAndEinstein.L1Boost4 ![w, 0, 0])ᵀ *
          SchwarzschildAndEinstein.gStaticPPN4 1 U *
          SchwarzschildAndEinstein.L1Boost4 ![w, 0, 0]) *ᵥ
          ![(1 : ℝ), cPlusBoostedPPN U w, 0, 0]) = 0) ∧
    HasDerivAt (fun w => cPlusBoostedPPN U w) (4 * U / (1 + 2 * U)) (0 : ℝ) ∧
    HasDerivAt (fun x : ℝ => 4 * x / (1 + 2 * x)) (4 : ℝ) (0 : ℝ) ∧
    HasDerivAt (fun x : ℝ => 1 - 1 / (1 + 2 * x) ^ 2) (4 : ℝ) (0 : ℝ) ∧
    4 * U / (1 + 2 * U) - (1 - 1 / (1 + 2 * U) ^ 2) = 4 * U ^ 2 / (1 + 2 * U) ^ 2 ∧
    HasDerivAt (fun w => SpecialRelativity.velAdd (Real.sqrt ((1 - 2 * U) / (1 + 2 * U))) w)
      (4 * U / (1 + 2 * U)) 0 := by
  have h1m_pos : 0 < 1 - 2 * U := by linarith
  have h1p_pos : 0 < 1 + 2 * U := by linarith
  have hdisc_pos : 0 < 1 - 4 * U ^ 2 := by nlinarith
  have hdisc_sq : Real.sqrt (1 - 4 * U ^ 2) ^ 2 = 1 - 4 * U ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hquad : ∀ w : ℝ, |w| < 1 →
      0 < 1 + 2 * U - (1 - 2 * U) * w ^ 2 ∧
      (![(1 : ℝ), cPlusBoostedPPN U w, 0, 0]) ⬝ᵥ
        (((SchwarzschildAndEinstein.L1Boost4 ![w, 0, 0])ᵀ *
          SchwarzschildAndEinstein.gStaticPPN4 1 U *
          SchwarzschildAndEinstein.L1Boost4 ![w, 0, 0]) *ᵥ
          ![(1 : ℝ), cPlusBoostedPPN U w, 0, 0]) = 0 := by
    intro w hw
    have hw2 : w ^ 2 < 1 := by rw [abs_lt] at hw; nlinarith
    have hden_pos : 0 < 1 + 2 * U - (1 - 2 * U) * w ^ 2 := by nlinarith
    refine ⟨hden_pos, ?_⟩
    have hpoly : ∀ c : ℝ,
        (![(1 : ℝ), c, 0, 0]) ⬝ᵥ
          (((SchwarzschildAndEinstein.L1Boost4 ![w, 0, 0])ᵀ *
            SchwarzschildAndEinstein.gStaticPPN4 1 U *
            SchwarzschildAndEinstein.L1Boost4 ![w, 0, 0]) *ᵥ
            ![(1 : ℝ), c, 0, 0]) =
          (1 + 2 * U - (1 - 2 * U) * w ^ 2) * c ^ 2 - 8 * U * w * c -
            ((1 - 2 * U) - (1 + 2 * U) * w ^ 2) := by
      intro c
      simp [SchwarzschildAndEinstein.L1Boost4, SchwarzschildAndEinstein.gStaticPPN4,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four]
      ring
    rw [hpoly (cPlusBoostedPPN U w)]
    unfold cPlusBoostedPPN
    set d : ℝ := 1 + 2 * U - (1 - 2 * U) * w ^ 2
    have hd : d ≠ 0 := hden_pos.ne'
    have hnum : (4 * U * w + (1 - w ^ 2) * Real.sqrt (1 - 4 * U ^ 2)) ^ 2 -
        8 * U * w * (4 * U * w + (1 - w ^ 2) * Real.sqrt (1 - 4 * U ^ 2)) -
        d * ((1 - 2 * U) - (1 + 2 * U) * w ^ 2) = 0 := by
      dsimp only [d]
      linear_combination (1 - w ^ 2) ^ 2 * hdisc_sq
    calc d * ((4 * U * w + (1 - w ^ 2) * Real.sqrt (1 - 4 * U ^ 2)) / d) ^ 2 -
          8 * U * w * ((4 * U * w + (1 - w ^ 2) * Real.sqrt (1 - 4 * U ^ 2)) / d) -
          ((1 - 2 * U) - (1 + 2 * U) * w ^ 2)
        = ((4 * U * w + (1 - w ^ 2) * Real.sqrt (1 - 4 * U ^ 2)) ^ 2 -
            8 * U * w * (4 * U * w + (1 - w ^ 2) * Real.sqrt (1 - 4 * U ^ 2)) -
            d * ((1 - 2 * U) - (1 + 2 * U) * w ^ 2)) / d := by
          field_simp [hd]
      _ = 0 := by rw [hnum, zero_div]
  have hdw : HasDerivAt (fun w => cPlusBoostedPPN U w) (4 * U / (1 + 2 * U)) (0 : ℝ) := by
    have hid : HasDerivAt (fun w : ℝ => w) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
    have hw2 : HasDerivAt (fun w : ℝ => w ^ 2) (0 : ℝ) (0 : ℝ) := by
      simpa using (hid.fun_pow 2).congr_deriv (by simp)
    have hnum : HasDerivAt (fun w => 4 * U * w + (1 - w ^ 2) * Real.sqrt (1 - 4 * U ^ 2))
        (4 * U) (0 : ℝ) := by
      have ha := hid.const_mul (4 * U)
      have hb := ((hw2.const_sub 1).mul_const (Real.sqrt (1 - 4 * U ^ 2)))
      refine (ha.fun_add hb).congr_deriv ?_; ring
    have hden : HasDerivAt (fun w => 1 + 2 * U - (1 - 2 * U) * w ^ 2) (0 : ℝ) (0 : ℝ) := by
      have h := (hw2.const_mul (1 - 2 * U)).const_sub (1 + 2 * U)
      refine h.congr_deriv ?_; ring
    have hq := hnum.fun_div hden (by simp; exact h1p_pos.ne')
    refine hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl) |>.congr_deriv ?_
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
    field_simp [h1p_pos.ne']
  have hid0 : HasDerivAt (fun x : ℝ => x) 1 (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
  have hdU1 : HasDerivAt (fun x => 4 * x / (1 + 2 * x)) 4 (0 : ℝ) := by
    have hq := (hid0.const_mul 4).fun_div ((hid0.const_mul 2).const_add 1) (by norm_num)
    refine hq.congr_deriv ?_; ring
  have hdU2 : HasDerivAt (fun x => 1 - 1 / (1 + 2 * x) ^ 2) 4 (0 : ℝ) := by
    have h2 : HasDerivAt (fun x => (1 + 2 * x) ^ 2) 4 (0 : ℝ) := by
      have h := ((hid0.const_mul 2).const_add 1).fun_pow 2
      refine h.congr_deriv ?_; norm_num
    have hq := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div h2 (by norm_num)).const_sub 1
    refine hq.congr_deriv ?_; ring
  have hsplit : 4 * U / (1 + 2 * U) - (1 - 1 / (1 + 2 * U) ^ 2) = 4 * U ^ 2 / (1 + 2 * U) ^ 2 := by
    field_simp [h1p_pos.ne']; ring
  have hvel : HasDerivAt (fun w => SpecialRelativity.velAdd (Real.sqrt ((1 - 2 * U) / (1 + 2 * U))) w)
      (4 * U / (1 + 2 * U)) 0 := by
    set c_loc := Real.sqrt ((1 - 2 * U) / (1 + 2 * U))
    have hc2 : c_loc ^ 2 = (1 - 2 * U) / (1 + 2 * U) :=
      Real.sq_sqrt (div_nonneg h1m_pos.le h1p_pos.le)
    have hnum := hid0.const_add c_loc
    have hden := (hid0.const_mul c_loc).const_add 1
    have hq := hnum.fun_div hden (by simp)
    refine hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl) |>.congr_deriv ?_
    have hcalc : (1 * 1 - c_loc * c_loc) / 1 ^ 2 = 4 * U / (1 + 2 * U) := by
      rw [show c_loc * c_loc = c_loc ^ 2 by ring, hc2]
      field_simp [h1p_pos.ne']; ring
    simpa using hcalc
  exact ⟨hquad, hdw, hdU1, hdU2, hsplit, hvel⟩

private lemma uFresnel_unit {n v : ℝ} (hn : 1 ≤ n) (hv : |v| < 1 / n) :
    0 < n ^ 2 - v ^ 2 ∧
    0 ≤ (n ^ 2 - 1) * (1 - v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) ∧
    0 < (1 - n ^ 2 * v ^ 2) / (n ^ 2 - v ^ 2) ∧
    0 ≤ (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) ∧
    uFresnel n v ⬝ᵥ uFresnel n v = 1 := by
  have hn_pos : 0 < n := by linarith
  have hvn_sq : n ^ 2 * v ^ 2 < 1 := by
    have hab := abs_lt.mp hv
    have h1 : |n * v| < 1 := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact (lt_div_iff₀' hn_pos).mp hv
    have h2 := abs_lt.mp h1
    nlinarith
  have hv_sq : v ^ 2 < 1 := by
    have : 1 ≤ n ^ 2 := by nlinarith
    nlinarith [sq_nonneg v]
  have hden_pos : 0 < n ^ 2 - v ^ 2 := by nlinarith
  have hap_nn : 0 ≤ (n ^ 2 - 1) * (1 - v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) := by
    have h1 : 0 ≤ n ^ 2 - 1 := by nlinarith
    positivity
  have ha0_pos : 0 < (1 - n ^ 2 * v ^ 2) / (n ^ 2 - v ^ 2) :=
    div_pos (sub_pos.mpr hvn_sq) hden_pos
  have ham_nn : 0 ≤ (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) := by
    have h1 : 0 ≤ n ^ 2 - 1 := by nlinarith
    positivity
  have h2den : 2 * (n ^ 2 - v ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hden_pos.ne'
  have hdot : uFresnel n v ⬝ᵥ uFresnel n v = 1 := by
    have hsp : Real.sqrt ((n ^ 2 - 1) * (1 - v) ^ 2 / (2 * (n ^ 2 - v ^ 2))) ^ 2 =
        (n ^ 2 - 1) * (1 - v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) := Real.sq_sqrt hap_nn
    have hs0 : Real.sqrt ((1 - n ^ 2 * v ^ 2) / (n ^ 2 - v ^ 2)) ^ 2 =
        (1 - n ^ 2 * v ^ 2) / (n ^ 2 - v ^ 2) := Real.sq_sqrt ha0_pos.le
    have hsm : Real.sqrt ((n ^ 2 - 1) * (1 + v) ^ 2 / (2 * (n ^ 2 - v ^ 2))) ^ 2 =
        (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) := Real.sq_sqrt ham_nn
    have ht0 : uFresnel n v 0 * uFresnel n v 0 =
        (n ^ 2 - 1) * (1 - v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) := by
      simp [uFresnel, ← sq, hsp]
    have ht1 : uFresnel n v 1 * uFresnel n v 1 =
        (1 - n ^ 2 * v ^ 2) / (n ^ 2 - v ^ 2) := by
      simp [uFresnel, ← sq, hs0]
    have ht2 : uFresnel n v 2 * uFresnel n v 2 =
        (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) := by
      simp [uFresnel, ← sq, hsm]
    unfold dotProduct
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    rw [show (1 - n ^ 2 * v ^ 2) / (n ^ 2 - v ^ 2) =
        2 * (1 - n ^ 2 * v ^ 2) / (2 * (n ^ 2 - v ^ 2)) by field_simp [hden_pos.ne']]
    rw [← add_div, ← add_div, div_eq_one_iff_eq h2den]
    ring
  exact ⟨hden_pos, hap_nn, ha0_pos, ham_nn, hdot⟩

private lemma coinFresnel_orthog_and_unitary {n v k : ℝ} (hn : 1 ≤ n) (hv : |v| < 1 / n) :
    (coinFresnel n v)ᵀ = coinFresnel n v ∧
    (coinFresnel n v)ᵀ * coinFresnel n v = 1 ∧
    coinFresnel n v * (coinFresnel n v)ᵀ = 1 ∧
    (coinFresnel n v).det = -1 ∧
    (U_walk3_Fresnel n v k)ᴴ * U_walk3_Fresnel n v k = 1 ∧
    U_walk3_Fresnel n v k * (U_walk3_Fresnel n v k)ᴴ = 1 ∧
    (∀ ψ : Fin 3 → ℂ, ∑ i : Fin 3, ‖(U_walk3_Fresnel n v k *ᵥ ψ) i‖ ^ 2 = ∑ i : Fin 3, ‖ψ i‖ ^ 2) := by
  obtain ⟨_, _, _, _, hdot⟩ := uFresnel_unit hn hv
  have hsymm : (coinFresnel n v)ᵀ = coinFresnel n v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coinFresnel, Matrix.vecMulVec_apply] <;> ring
  have hsq : coinFresnel n v * coinFresnel n v = 1 := by
    have hdot_eq : ∑ l : Fin 3, uFresnel n v l * uFresnel n v l = 1 := by
      simpa [dotProduct] using hdot
    ext i j
    simp only [coinFresnel, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Matrix.one_apply]
    have hmul : ∀ l : Fin 3,
        ((if i = l then (1 : ℝ) else 0) - 2 * (uFresnel n v i * uFresnel n v l)) *
          ((if l = j then (1 : ℝ) else 0) - 2 * (uFresnel n v l * uFresnel n v j)) =
        ((if i = l then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)) -
          2 * ((if i = l then (1 : ℝ) else 0) * (uFresnel n v l * uFresnel n v j)) -
          2 * (uFresnel n v i * uFresnel n v l * (if l = j then (1 : ℝ) else 0)) +
          4 * (uFresnel n v i * uFresnel n v j) * (uFresnel n v l * uFresnel n v l) := fun l => by
      ring
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ l : Fin 3, (if i = l then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [Ne.symm hl]) (fun h => (h (Finset.mem_univ i)).elim)]
      simp
    have h2 : (∑ l : Fin 3, (if i = l then (1 : ℝ) else 0) * (uFresnel n v l * uFresnel n v j)) =
        uFresnel n v i * uFresnel n v j := by
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [Ne.symm hl]) (fun h => (h (Finset.mem_univ i)).elim)]
      simp
    have h3 : (∑ l : Fin 3, uFresnel n v i * uFresnel n v l * (if l = j then (1 : ℝ) else 0)) =
        uFresnel n v i * uFresnel n v j := by
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (fun h => (h (Finset.mem_univ j)).elim)]
      simp
    rw [h1, h2, h3, hdot_eq]
    ring
  have hdet : (coinFresnel n v).det = -1 := by
    rw [Matrix.det_fin_three]
    have hdot3 : uFresnel n v 0 ^ 2 + uFresnel n v 1 ^ 2 + uFresnel n v 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
    simp only [coinFresnel, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h01, h02, h10, h12, h20, h21, ↓reduceIte]
    linear_combination -2 * hdot3
  have hexp_conj : ∀ y : ℂ, (starRingEnd ℂ) (Complex.exp y) = Complex.exp ((starRingEnd ℂ) y) :=
    fun y => (Complex.exp_conj y).symm
  have h00_l : (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ))) *
      Complex.exp (Complex.I * (k : ℂ)) = 1 := by
    rw [hexp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
      show -Complex.I * (k : ℂ) + Complex.I * (k : ℂ) = 0 by ring, Complex.exp_zero]
  have h22_l : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (k : ℂ)))) *
      Complex.exp (-(Complex.I * (k : ℂ))) = 1 := by
    rw [hexp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
      show -(-Complex.I * (k : ℂ)) + -(Complex.I * (k : ℂ)) = 0 by ring, Complex.exp_zero]
  have h00_r : Complex.exp (Complex.I * (k : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ))) = 1 := by
    rw [mul_comm, h00_l]
  have h22_r : Complex.exp (-(Complex.I * (k : ℂ))) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (k : ℂ)))) = 1 := by
    rw [mul_comm, h22_l]
  have hS_l : (HorizonInversionAndLatticeTurnaround.shiftDiag3 k)ᴴ *
      HorizonInversionAndLatticeTurnaround.shiftDiag3 k = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [HorizonInversionAndLatticeTurnaround.shiftDiag3, Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [Complex.star_def] using h00_l
    · simpa [Complex.star_def] using h22_l
  have hS_r : HorizonInversionAndLatticeTurnaround.shiftDiag3 k *
      (HorizonInversionAndLatticeTurnaround.shiftDiag3 k)ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [HorizonInversionAndLatticeTurnaround.shiftDiag3, Matrix.mul_apply, Fin.sum_univ_three]
    · simpa [Complex.star_def] using h00_r
    · simpa [Complex.star_def] using h22_r
  have hC_herm : (coinFresnelC n v)ᴴ = coinFresnelC n v := by
    ext i j
    have hij : coinFresnel n v j i = coinFresnel n v i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm i) j
    simp only [coinFresnelC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, hij]
  have hC_sq : coinFresnelC n v * coinFresnelC n v = 1 := by
    ext i j
    have hm : (coinFresnelC n v * coinFresnelC n v) i j =
        (((coinFresnel n v * coinFresnel n v) i j : ℝ) : ℂ) := by
      simp [coinFresnelC, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hm, hsq]
    fin_cases i <;> fin_cases j <;> simp
  have hU_l : (U_walk3_Fresnel n v k)ᴴ * U_walk3_Fresnel n v k = 1 := by
    unfold U_walk3_Fresnel
    rw [Matrix.conjTranspose_mul, hC_herm, mul_assoc (coinFresnelC n v),
      ← mul_assoc (HorizonInversionAndLatticeTurnaround.shiftDiag3 k)ᴴ, hS_l, one_mul, hC_sq]
  have hU_r : U_walk3_Fresnel n v k * (U_walk3_Fresnel n v k)ᴴ = 1 := by
    unfold U_walk3_Fresnel
    rw [Matrix.conjTranspose_mul, hC_herm, mul_assoc (HorizonInversionAndLatticeTurnaround.shiftDiag3 k),
      ← mul_assoc (coinFresnelC n v), hC_sq, one_mul, hS_r]
  have hnorm : ∀ ψ : Fin 3 → ℂ,
      ∑ i : Fin 3, ‖(U_walk3_Fresnel n v k *ᵥ ψ) i‖ ^ 2 = ∑ i : Fin 3, ‖ψ i‖ ^ 2 := by
    intro ψ
    apply Complex.ofReal_injective
    have hdot_adj : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (φ w : Fin 3 → ℂ),
        star φ ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ φ) ⬝ᵥ w := fun A φ w => by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have lhs_eq : ((∑ i : Fin 3, ‖(U_walk3_Fresnel n v k *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ) =
        star (U_walk3_Fresnel n v k *ᵥ ψ) ⬝ᵥ (U_walk3_Fresnel n v k *ᵥ ψ) := by
      simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        dotProduct, Pi.star_apply, Complex.star_def]
    have rhs_eq : ((∑ i : Fin 3, ‖ψ i‖ ^ 2 : ℝ) : ℂ) = star ψ ⬝ᵥ ψ := by
      simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        dotProduct, Pi.star_apply, Complex.star_def]
    rw [lhs_eq, rhs_eq, hdot_adj, Matrix.mulVec_mulVec, hU_l, Matrix.one_mulVec]
  exact ⟨hsymm, by rw [hsymm]; exact hsq, by rw [hsymm]; exact hsq, hdet, hU_l, hU_r, hnorm⟩

private lemma coinFresnel_at_zero {n : ℝ} (hn : 1 ≤ n) :
    coinFresnel n 0 = HorizonInversionAndLatticeTurnaround.coinE1 (1 / n) ∧
    (∀ k : ℝ, U_walk3_Fresnel n 0 k = HorizonInversionAndLatticeTurnaround.U_walk3 (1 / n) k) := by
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn1 : 0 ≤ n ^ 2 - 1 := by nlinarith
  have h1n2 : 1 - (1 / n) ^ 2 = (n ^ 2 - 1) / n ^ 2 := by field_simp [hn_ne]
  have hs0 : Real.sqrt ((n ^ 2 - 1) * (1 - 0) ^ 2 / (2 * (n ^ 2 - 0 ^ 2))) =
      Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2 := by
    rw [show (n ^ 2 - 1) * (1 - (0 : ℝ)) ^ 2 / (2 * (n ^ 2 - (0 : ℝ) ^ 2)) =
      (1 - (1 / n) ^ 2) / 2 by field_simp [hn_ne]; ring,
      Real.sqrt_div (by rw [h1n2]; exact div_nonneg hn1 (sq_nonneg n))]
  have hs1 : Real.sqrt ((1 - n ^ 2 * 0 ^ 2) / (n ^ 2 - 0 ^ 2)) = 1 / n := by
    rw [show (1 - n ^ 2 * (0 : ℝ) ^ 2) / (n ^ 2 - (0 : ℝ) ^ 2) = (1 / n) ^ 2 by
      field_simp [hn_ne]; ring, Real.sqrt_sq (by positivity)]
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_sq : Real.sqrt (1 - (1 / n) ^ 2) * Real.sqrt (1 - (1 / n) ^ 2) = 1 - (1 / n) ^ 2 :=
    Real.mul_self_sqrt (by rw [h1n2]; exact div_nonneg hn1 (sq_nonneg n))
  have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_div : (Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2) *
      (Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2) = (1 - (1 / n) ^ 2) / 2 := by
    rw [div_mul_div_comm, h2_sq, hs_sq]
  have h2_inv : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := (div_eq_iff h2_ne).mpr h2_sq.symm
  have hu0 : uFresnel n 0 0 = Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2 := hs0
  have hu1 : uFresnel n 0 1 = -(1 / n) := congrArg Neg.neg hs1
  have hu2 : uFresnel n 0 2 = -(Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2) := by
    change -Real.sqrt ((n ^ 2 - 1) * (1 + (0 : ℝ)) ^ 2 / (2 * (n ^ 2 - (0 : ℝ) ^ 2))) = _
    rw [show (1 + (0 : ℝ)) = 1 - 0 by ring, hs0]
  have hdiag0 : 1 - 2 * (uFresnel n 0 0 * uFresnel n 0 0) = (1 / n) ^ 2 := by
    rw [hu0, hs_div]; ring
  have hdiag1 : 1 - 2 * (uFresnel n 0 1 * uFresnel n 0 1) = 1 - 2 * (1 / n) ^ 2 := by
    rw [hu1]; ring
  have hdiag2 : 1 - 2 * (uFresnel n 0 2 * uFresnel n 0 2) = (1 / n) ^ 2 := by
    rw [hu2, neg_mul_neg, hs_div]; ring
  have hoff01 : -(2 * (uFresnel n 0 0 * uFresnel n 0 1)) =
      Real.sqrt 2 * (1 / n) * Real.sqrt (1 - (1 / n) ^ 2) := by
    rw [hu0, hu1, show -(2 * (Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2 * -(1 / n))) =
      (2 / Real.sqrt 2) * (1 / n) * Real.sqrt (1 - (1 / n) ^ 2) by ring, h2_inv]
  have hoff02 : -(2 * (uFresnel n 0 0 * uFresnel n 0 2)) = 1 - (1 / n) ^ 2 := by
    rw [hu0, hu2, show -(2 * (Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2 *
      -(Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2))) = 2 * (Real.sqrt (1 - (1 / n) ^ 2) /
      Real.sqrt 2 * (Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2)) by ring, hs_div]; ring
  have hoff12 : -(2 * (uFresnel n 0 1 * uFresnel n 0 2)) =
      -Real.sqrt 2 * (1 / n) * Real.sqrt (1 - (1 / n) ^ 2) := by
    rw [hu1, hu2, show -(2 * (-(1 / n) * -(Real.sqrt (1 - (1 / n) ^ 2) / Real.sqrt 2))) =
      -((2 / Real.sqrt 2) * (1 / n) * Real.sqrt (1 - (1 / n) ^ 2)) by ring, h2_inv]; ring
  have hcoin : coinFresnel n 0 = HorizonInversionAndLatticeTurnaround.coinE1 (1 / n) := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [coinFresnel, HorizonInversionAndLatticeTurnaround.coinE1, Matrix.vecMulVec_apply]
    · simpa using hdiag0
    · simpa using hoff01
    · simpa using hoff02
    · rw [mul_comm (uFresnel n 0 1)]; simpa using hoff01
    · simpa using hdiag1
    · simpa using hoff12
    · rw [mul_comm (uFresnel n 0 2)]; simpa using hoff02
    · rw [mul_comm (uFresnel n 0 2)]; simpa using hoff12
    · simpa using hdiag2
  refine ⟨hcoin, fun k => ?_⟩
  unfold U_walk3_Fresnel HorizonInversionAndLatticeTurnaround.U_walk3 coinFresnelC
    HorizonInversionAndLatticeTurnaround.coinE1C
  rw [hcoin]

private lemma walk3_fresnel_charpoly {n v k : ℝ} (hn : 1 ≤ n) (hv : |v| < 1 / n) (lam : ℂ) :
    let den := n ^ 2 - v ^ 2
    let a_p := (n ^ 2 - 1) * (1 - v) ^ 2 / (2 * den)
    let a_0 := (1 - n ^ 2 * v ^ 2) / den
    let a_m := (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * den)
    let z := Complex.exp (Complex.I * (k : ℂ))
    let z_inv := Complex.exp (-Complex.I * (k : ℂ))
    let c2 : ℂ := ((1 - 2 * a_0 : ℝ) : ℂ) + ((1 - 2 * a_p : ℝ) : ℂ) * z +
      ((1 - 2 * a_m : ℝ) : ℂ) * z_inv
    let c1 : ℂ := ((1 - 2 * a_0 : ℝ) : ℂ) + ((1 - 2 * a_p : ℝ) : ℂ) * z_inv +
      ((1 - 2 * a_m : ℝ) : ℂ) * z
    Matrix.det (U_walk3_Fresnel n v k - lam • 1) =
      -lam ^ 3 + c2 * lam ^ 2 + c1 * lam - 1 := by
  intro den a_p a_0 a_m z z_inv c2 c1
  obtain ⟨hden_pos, hap_nn, ha0_pos, ham_nn, hdot⟩ := uFresnel_unit hn hv
  have hsum_a : a_p + a_0 + a_m = 1 := by
    dsimp only [a_p, a_0, a_m, den]; field_simp [hden_pos.ne']; ring
  have hz : z * z_inv = 1 := by
    dsimp only [z, z_inv]
    rw [← Complex.exp_add, show Complex.I * (k : ℂ) + -Complex.I * (k : ℂ) = 0 by ring,
      Complex.exp_zero]
  set u0 : ℂ := ((uFresnel n v 0 : ℝ) : ℂ)
  set u1 : ℂ := ((uFresnel n v 1 : ℝ) : ℂ)
  set u2 : ℂ := ((uFresnel n v 2 : ℝ) : ℂ)
  have hu02 : u0 ^ 2 = (a_p : ℂ) := by
    dsimp only [u0, uFresnel, a_p, den]
    exact_mod_cast Real.sq_sqrt hap_nn
  have hu12 : u1 ^ 2 = (a_0 : ℂ) := by
    dsimp only [u1, uFresnel, a_0, den]
    have h : (-Real.sqrt ((1 - n ^ 2 * v ^ 2) / (n ^ 2 - v ^ 2))) ^ 2 =
        (1 - n ^ 2 * v ^ 2) / (n ^ 2 - v ^ 2) := by
      rw [neg_sq]; exact Real.sq_sqrt ha0_pos.le
    exact_mod_cast h
  have hu22 : u2 ^ 2 = (a_m : ℂ) := by
    dsimp only [u2, uFresnel, a_m, den]
    have h : (-Real.sqrt ((n ^ 2 - 1) * (1 + v) ^ 2 / (2 * (n ^ 2 - v ^ 2)))) ^ 2 =
        (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * (n ^ 2 - v ^ 2)) := by
      rw [neg_sq]; exact Real.sq_sqrt ham_nn
    exact_mod_cast h
  have hdet_eq : Matrix.det (U_walk3_Fresnel n v k - lam • 1) =
      (z * (1 - 2 * u0 ^ 2) - lam) *
        ((1 - 2 * u1 ^ 2 - lam) * (z_inv * (1 - 2 * u2 ^ 2) - lam) -
          (-2 * u1 * u2) * (z_inv * (-2 * u2 * u1))) -
      (z * (-2 * u0 * u1)) *
        ((-2 * u1 * u0) * (z_inv * (1 - 2 * u2 ^ 2) - lam) -
          (-2 * u1 * u2) * (z_inv * (-2 * u2 * u0))) +
      (z * (-2 * u0 * u2)) *
        ((-2 * u1 * u0) * (z_inv * (-2 * u2 * u1)) -
          (1 - 2 * u1 ^ 2 - lam) * (z_inv * (-2 * u2 * u0))) := by
    rw [Matrix.det_fin_three]
    have hm : ∀ i j : Fin 3, (U_walk3_Fresnel n v k - lam • 1) i j =
        (HorizonInversionAndLatticeTurnaround.shiftDiag3 k i i) *
          (coinFresnelC n v i j) - (if i = j then lam else 0) := fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [U_walk3_Fresnel, HorizonInversionAndLatticeTurnaround.shiftDiag3, Matrix.mul_apply,
          Fin.sum_univ_three]
    simp only [hm]
    simp only [coinFresnelC, coinFresnel, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      HorizonInversionAndLatticeTurnaround.shiftDiag3, Matrix.diagonal_apply]
    simp only [Fin.isValue, ↓reduceIte]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h01, h02, h10, h12, h20, h21, ↓reduceIte]
    dsimp only [u0, u1, u2, z, z_inv]
    push_cast
    ring
  rw [hdet_eq]
  have hsum_c : (a_p : ℂ) + (a_0 : ℂ) + (a_m : ℂ) = 1 := by exact_mod_cast hsum_a
  have hpoly : (z * (1 - 2 * u0 ^ 2) - lam) *
        ((1 - 2 * u1 ^ 2 - lam) * (z_inv * (1 - 2 * u2 ^ 2) - lam) -
          (-2 * u1 * u2) * (z_inv * (-2 * u2 * u1))) -
      (z * (-2 * u0 * u1)) *
        ((-2 * u1 * u0) * (z_inv * (1 - 2 * u2 ^ 2) - lam) -
          (-2 * u1 * u2) * (z_inv * (-2 * u2 * u0))) +
      (z * (-2 * u0 * u2)) *
        ((-2 * u1 * u0) * (z_inv * (-2 * u2 * u1)) -
          (1 - 2 * u1 ^ 2 - lam) * (z_inv * (-2 * u2 * u0))) =
      -lam ^ 3 + c2 * lam ^ 2 + c1 * lam - 1 := by
    have hsimp : (z * (1 - 2 * u0 ^ 2) - lam) *
        ((1 - 2 * u1 ^ 2 - lam) * (z_inv * (1 - 2 * u2 ^ 2) - lam) -
          (-2 * u1 * u2) * (z_inv * (-2 * u2 * u1))) -
      (z * (-2 * u0 * u1)) *
        ((-2 * u1 * u0) * (z_inv * (1 - 2 * u2 ^ 2) - lam) -
          (-2 * u1 * u2) * (z_inv * (-2 * u2 * u0))) +
      (z * (-2 * u0 * u2)) *
        ((-2 * u1 * u0) * (z_inv * (-2 * u2 * u1)) -
          (1 - 2 * u1 ^ 2 - lam) * (z_inv * (-2 * u2 * u0))) =
      -lam ^ 3 + ((1 - 2 * u1 ^ 2) + (1 - 2 * u0 ^ 2) * z + (1 - 2 * u2 ^ 2) * z_inv) * lam ^ 2 +
        (z * (-1 + 2 * u0 ^ 2 + 2 * u1 ^ 2) + z_inv * (-1 + 2 * u1 ^ 2 + 2 * u2 ^ 2) +
          z * z_inv * (-1 + 2 * u0 ^ 2 + 2 * u2 ^ 2)) * lam +
        z * z_inv * (1 - 2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) := by ring
    rw [hsimp, hu02, hu12, hu22]
    dsimp only [c2, c1]
    push_cast
    linear_combination (2 * lam * z + 2 * lam * z_inv + 2 * lam - 2) * hsum_c +
      ((-1 + 2 * (a_p : ℂ) + 2 * (a_m : ℂ)) * lam +
        (1 - 2 * ((a_p : ℂ) + (a_0 : ℂ) + (a_m : ℂ)))) * hz
  exact hpoly

private lemma fresnelDispReal_equiv_and_roots {n v k : ℝ}
    (hn : 1 ≤ n) (hv : |v| < 1 / n) :
    (∀ E : ℝ,
      Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E : ℂ)) • 1) =
        -(Complex.exp (Complex.I * ((3 * E / 2 : ℝ) : ℂ))) * (fresnelDispReal n v k E : ℂ) ∧
      (Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 ↔
        fresnelDispReal n v k E = 0)) ∧
    (1 < n → 0 < k → k < Real.pi →
      (∃ E_plus ∈ Set.Ioo 0 k,
        Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E_plus : ℂ)) • 1) = 0) ∧
      (∃ E_minus ∈ Set.Ioo (-k) 0,
        Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E_minus : ℂ)) • 1) = 0)) := by
  obtain ⟨hden_pos, _, ha0_pos, _, _⟩ := uFresnel_unit hn hv
  have hexp_cos : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := fun x => by
    have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
    have h2 : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    apply Complex.ext
    · simp only [Complex.add_re, h1, h2, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      norm_num; ring
    · simp only [Complex.add_im, h1, h2, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
  have heq_clean : ∀ E : ℝ,
      Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E : ℂ)) • 1) =
        -(Complex.exp (Complex.I * ((3 * E / 2 : ℝ) : ℂ))) * (fresnelDispReal n v k E : ℂ) := by
    intro E
    rw [walk3_fresnel_charpoly hn hv (Complex.exp (Complex.I * (E : ℂ)))]
    set s := Complex.exp (Complex.I * ((E / 2 : ℝ) : ℂ))
    set si := Complex.exp (-Complex.I * ((E / 2 : ℝ) : ℂ))
    set z := Complex.exp (Complex.I * (k : ℂ))
    set zi := Complex.exp (-Complex.I * (k : ℂ))
    have hs3 : Complex.exp (Complex.I * ((3 * E / 2 : ℝ) : ℂ)) = s ^ 3 := by
      dsimp only [s]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hs2 : Complex.exp (Complex.I * (E : ℂ)) = s ^ 2 := by
      dsimp only [s]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hsi : s * si = 1 := by
      dsimp only [s, si]; rw [← Complex.exp_add, show Complex.I * ((E / 2 : ℝ) : ℂ) +
        -Complex.I * ((E / 2 : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
    have hs_sum : s ^ 3 + si ^ 3 = 2 * (Real.cos (3 * E / 2) : ℂ) := by
      have h1 : s ^ 3 = Complex.exp (Complex.I * ((3 * E / 2 : ℝ) : ℂ)) := hs3.symm
      have h2 : si ^ 3 = Complex.exp (-Complex.I * ((3 * E / 2 : ℝ) : ℂ)) := by
        dsimp only [si]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [h1, h2, hexp_cos]
    have hs1_sum : s + si = 2 * (Real.cos (E / 2) : ℂ) := hexp_cos (E / 2)
    have hzs : z * s + zi * si = 2 * (Real.cos (k + E / 2) : ℂ) := by
      have h1 : z * s = Complex.exp (Complex.I * ((k + E / 2 : ℝ) : ℂ)) := by
        dsimp only [z, s]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : zi * si = Complex.exp (-Complex.I * ((k + E / 2 : ℝ) : ℂ)) := by
        dsimp only [zi, si]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2, hexp_cos]
    have hzis : zi * s + z * si = 2 * (Real.cos (-k + E / 2) : ℂ) := by
      have h1 : zi * s = Complex.exp (Complex.I * ((-k + E / 2 : ℝ) : ℂ)) := by
        dsimp only [zi, s]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : z * si = Complex.exp (-Complex.I * ((-k + E / 2 : ℝ) : ℂ)) := by
        dsimp only [z, si]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2, hexp_cos]
    rw [hs2, hs3]
    dsimp only [fresnelDispReal]
    have hmul2 : ∀ c x : ℂ, (2 : ℂ) * (c * x) = c * ((2 : ℂ) * x) := fun c x => by ring
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.ofReal_one, mul_add, hmul2]
    rw [← hs_sum, ← hs1_sum, ← hzs, ← hzis]
    have hsi_pow : s ^ 3 * si ^ 3 = 1 := by rw [← mul_pow, hsi, one_pow]
    have hid_alg : ∀ c0 cp cm : ℂ,
        -(s ^ 2) ^ 3 + (c0 + cp * z + cm * zi) * (s ^ 2) ^ 2 +
          (c0 + cp * zi + cm * z) * s ^ 2 - 1 =
        -(s ^ 3) * (s ^ 3 + si ^ 3 -
          (c0 * (s + si) + cp * (z * s + zi * si) + cm * (zi * s + z * si))) := by
      intro c0 cp cm
      linear_combination hsi_pow - (cp * zi * s ^ 2 + cm * z * s ^ 2 + c0 * s ^ 2) * hsi
    exact hid_alg _ _ _
  have hiff : ∀ E : ℝ,
      Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 ↔
        fresnelDispReal n v k E = 0 := by
    intro E
    rw [heq_clean E, mul_eq_zero, neg_eq_zero, or_iff_right (Complex.exp_ne_zero _),
      Complex.ofReal_eq_zero]
  refine ⟨fun E => ⟨heq_clean E, hiff E⟩, fun hn_gt hk0 hkπ => ?_⟩
  let den := n ^ 2 - v ^ 2
  let a_p := (n ^ 2 - 1) * (1 - v) ^ 2 / (2 * den)
  let a_0 := (1 - n ^ 2 * v ^ 2) / den
  let a_m := (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * den)
  have hsum_a : a_p + a_0 + a_m = 1 := by
    dsimp only [a_p, a_0, a_m, den]; field_simp [hden_pos.ne']; ring
  have hv_abs : |v| < 1 := lt_of_lt_of_le hv (div_le_one_of_le₀ hn (by linarith))
  have hv_lt1 : 1 - v > 0 := by linarith [(abs_lt.mp hv_abs).2]
  have hv_gt1 : 1 + v > 0 := by linarith [(abs_lt.mp hv_abs).1]
  have hn2_gt : 0 < n ^ 2 - 1 := by nlinarith
  have hap_pos : 0 < a_p := by dsimp only [a_p]; positivity
  have ham_pos : 0 < a_m := by dsimp only [a_m]; positivity
  have hF0 : fresnelDispReal n v k 0 = 8 * a_0 * Real.sin (k / 2) ^ 2 := by
    dsimp only [fresnelDispReal, a_p, a_0, a_m, den]
    simp only [mul_zero, zero_div, Real.cos_zero, add_zero, Real.cos_neg]
    have hcos : 1 - Real.cos k = 2 * Real.sin (k / 2) ^ 2 := by
      have hx : k = 2 * (k / 2) := by ring
      conv_lhs => rw [hx, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (k / 2)]
    have h1 : (2 : ℝ) * 1 - 2 * ((1 - 2 * a_0) * 1 + (1 - 2 * a_p) * Real.cos k +
        (1 - 2 * a_m) * Real.cos k) =
        4 * a_0 * (1 - Real.cos k) + 4 * (a_p + a_0 + a_m - 1) * Real.cos k := by ring
    change 2 * 1 - 2 * ((1 - 2 * a_0) * 1 + (1 - 2 * a_p) * Real.cos k +
      (1 - 2 * a_m) * Real.cos k) = 8 * a_0 * Real.sin (k / 2) ^ 2
    rw [h1, hsum_a, sub_self, mul_zero, zero_mul, add_zero, hcos]; ring
  have hFp : fresnelDispReal n v k k = -8 * a_p * Real.sin k * Real.sin (k / 2) := by
    have htrig : Real.cos (3 * k / 2) - Real.cos (k / 2) = -2 * Real.sin k * Real.sin (k / 2) := by
      have h1 : 3 * k / 2 = k + k / 2 := by ring
      have h2 : k / 2 = k - k / 2 := by ring
      rw [h1, Real.cos_add]
      conv_lhs => rhs; rw [h2, Real.cos_sub]
      ring
    have hcos_eq : Real.cos (-k + k / 2) = Real.cos (k / 2) := by
      rw [show -k + k / 2 = -(k / 2) by ring, Real.cos_neg]
    have hcos_eq2 : Real.cos (k + k / 2) = Real.cos (3 * k / 2) := by congr 1; ring
    dsimp only [fresnelDispReal, a_p, a_0, a_m, den]
    change 2 * Real.cos (3 * k / 2) - 2 * ((1 - 2 * a_0) * Real.cos (k / 2) +
      (1 - 2 * a_p) * Real.cos (k + k / 2) + (1 - 2 * a_m) * Real.cos (-k + k / 2)) =
      -8 * a_p * Real.sin k * Real.sin (k / 2)
    rw [hcos_eq, hcos_eq2]
    have h2 : 2 * Real.cos (3 * k / 2) - 2 * ((1 - 2 * a_0) * Real.cos (k / 2) +
        (1 - 2 * a_p) * Real.cos (3 * k / 2) + (1 - 2 * a_m) * Real.cos (k / 2)) =
        4 * a_p * (Real.cos (3 * k / 2) - Real.cos (k / 2)) +
          4 * (a_p + a_0 + a_m - 1) * Real.cos (k / 2) := by ring
    rw [h2, hsum_a, sub_self, mul_zero, zero_mul, add_zero, htrig]; ring
  have hFm : fresnelDispReal n v k (-k) = -8 * a_m * Real.sin k * Real.sin (k / 2) := by
    have htrig : Real.cos (3 * k / 2) - Real.cos (k / 2) = -2 * Real.sin k * Real.sin (k / 2) := by
      have h1 : 3 * k / 2 = k + k / 2 := by ring
      have h2 : k / 2 = k - k / 2 := by ring
      rw [h1, Real.cos_add]
      conv_lhs => rhs; rw [h2, Real.cos_sub]
      ring
    dsimp only [fresnelDispReal, a_p, a_0, a_m, den]
    change 2 * Real.cos (3 * (-k) / 2) - 2 * ((1 - 2 * a_0) * Real.cos (-k / 2) +
      (1 - 2 * a_p) * Real.cos (k + -k / 2) + (1 - 2 * a_m) * Real.cos (-k + -k / 2)) =
      -8 * a_m * Real.sin k * Real.sin (k / 2)
    rw [show 3 * (-k) / 2 = -(3 * k / 2) by ring, Real.cos_neg,
      show -k / 2 = -(k / 2) by ring, Real.cos_neg,
      show k + -(k / 2) = k / 2 by ring,
      show -k + -(k / 2) = -(3 * k / 2) by ring, Real.cos_neg]
    have h2 : 2 * Real.cos (3 * k / 2) - 2 * ((1 - 2 * a_0) * Real.cos (k / 2) +
        (1 - 2 * a_p) * Real.cos (k / 2) + (1 - 2 * a_m) * Real.cos (3 * k / 2)) =
        4 * a_m * (Real.cos (3 * k / 2) - Real.cos (k / 2)) +
          4 * (a_p + a_0 + a_m - 1) * Real.cos (k / 2) := by ring
    rw [h2, hsum_a, sub_self, mul_zero, zero_mul, add_zero, htrig]; ring
  have hsin_k : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hkπ
  have hsin_half : 0 < Real.sin (k / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hF0_pos : 0 < fresnelDispReal n v k 0 := by rw [hF0]; positivity
  have hFp_neg : fresnelDispReal n v k k < 0 := by
    rw [hFp]; nlinarith [mul_pos hap_pos (mul_pos hsin_k hsin_half)]
  have hFm_neg : fresnelDispReal n v k (-k) < 0 := by
    rw [hFm]; nlinarith [mul_pos ham_pos (mul_pos hsin_k hsin_half)]
  have hcont : Continuous (fun E => fresnelDispReal n v k E) := by
    unfold fresnelDispReal
    have hc1 : Continuous (fun E : ℝ => 2 * Real.cos (3 * E / 2)) :=
      continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2))
    have hc2 : Continuous (fun E : ℝ => Real.cos (E / 2)) :=
      Real.continuous_cos.comp (continuous_id.div_const 2)
    have hc3 : Continuous (fun E : ℝ => Real.cos (k + E / 2)) :=
      Real.continuous_cos.comp (continuous_const.add (continuous_id.div_const 2))
    have hc4 : Continuous (fun E : ℝ => Real.cos (-k + E / 2)) :=
      Real.continuous_cos.comp (continuous_const.add (continuous_id.div_const 2))
    exact hc1.sub (continuous_const.mul (((continuous_const.mul hc2).add
      (continuous_const.mul hc3)).add (continuous_const.mul hc4)))
  refine ⟨?_, ?_⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (-fresnelDispReal n v k 0) (-fresnelDispReal n v k k) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨Ep, hEp, hval⟩ := intermediate_value_Icc hk0.le hcont.neg.continuousOn hmem
    have hFp0 : fresnelDispReal n v k Ep = 0 := neg_eq_zero.mp hval
    have hne0 : Ep ≠ 0 := fun h => by rw [h] at hFp0; linarith
    have hnek : Ep ≠ k := fun h => by rw [h] at hFp0; linarith
    exact ⟨Ep, ⟨lt_of_le_of_ne hEp.1 hne0.symm, lt_of_le_of_ne hEp.2 hnek⟩, (hiff Ep).mpr hFp0⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (fresnelDispReal n v k (-k)) (fresnelDispReal n v k 0) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨Em, hEm, hval⟩ := intermediate_value_Icc (by linarith : -k ≤ 0) hcont.continuousOn hmem
    have hne0 : Em ≠ 0 := fun h => by rw [h] at hval; linarith
    have hnem : Em ≠ -k := fun h => by rw [h] at hval; linarith
    exact ⟨Em, ⟨lt_of_le_of_ne hEm.1 hnem.symm, lt_of_le_of_ne hEm.2 hne0⟩, (hiff Em).mpr hval⟩

private lemma walk3_fresnel_k0_group_velocity {n v : ℝ} (hn : 1 ≤ n) (hv : |v| < 1 / n) :
    (∀ w : ℝ,
      let P_lin : ℝ → ℂ := fun k =>
        Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * ((w * k : ℝ) : ℂ)) • 1)
      P_lin 0 = 0 ∧
      HasDerivAt P_lin 0 0 ∧
      deriv^[2] P_lin 0 =
        ((4 * (w - SpecialRelativity.velAdd (1 / n) v) *
          (w - SpecialRelativity.velAdd (-1 / n) v) : ℝ) : ℂ) ∧
      (deriv^[2] P_lin 0 = 0 ↔
        w = SpecialRelativity.velAdd (1 / n) v ∨ w = SpecialRelativity.velAdd (-1 / n) v)) ∧
    (∀ (E E' : ℝ → ℝ) (w a : ℝ),
      E 0 = 0 → E' 0 = w →
      (∀ᶠ k in 𝓝 (0 : ℝ), HasDerivAt E (E' k) k) →
      HasDerivAt E' a 0 →
      (∀ᶠ k in 𝓝 (0 : ℝ),
        Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E k : ℂ)) • 1) = 0) →
      deriv E 0 = SpecialRelativity.velAdd (1 / n) v ∨
      deriv E 0 = SpecialRelativity.velAdd (-1 / n) v) := by
  obtain ⟨hden_pos, _, _, _, _⟩ := uFresnel_unit hn hv
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hv_abs : |v| < 1 := lt_of_lt_of_le hv (div_le_one_of_le₀ hn hn_pos.le)
  have hnv_pos : 0 < n + v := by linarith [(abs_lt.mp hv_abs).1]
  have hnmv_pos : 0 < n - v := by linarith [(abs_lt.mp hv_abs).2]
  have h1pvn : 1 + v / n ≠ 0 := by
    rw [show 1 + v / n = (n + v) / n by field_simp [hn_ne]]
    exact (div_pos hnv_pos hn_pos).ne'
  have h1mvn : 1 - v / n ≠ 0 := by
    rw [show 1 - v / n = (n - v) / n by field_simp [hn_ne]]
    exact (div_pos hnmv_pos hn_pos).ne'
  let den := n ^ 2 - v ^ 2
  let a_p : ℝ := (n ^ 2 - 1) * (1 - v) ^ 2 / (2 * den)
  let a_0 : ℝ := (1 - n ^ 2 * v ^ 2) / den
  let a_m : ℝ := (n ^ 2 - 1) * (1 + v) ^ 2 / (2 * den)
  have hsum_a : a_p + a_0 + a_m = 1 := by
    dsimp only [a_p, a_0, a_m, den]; field_simp [hden_pos.ne']; ring
  have h2den : 2 * (n ^ 2 - v ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hden_pos.ne'
  have hfac : ∀ w : ℝ, w ^ 2 - (a_m - a_p) * w - a_0 =
      (w - SpecialRelativity.velAdd (1 / n) v) * (w - SpecialRelativity.velAdd (-1 / n) v) := by
    intro w
    unfold SpecialRelativity.velAdd
    have hp1 : 1 + (1 / n) * v ≠ 0 := by
      have : 1 + (1 / n) * v = 1 + v / n := by ring
      rw [this]; exact h1pvn
    have hm1 : 1 + (-1 / n) * v ≠ 0 := by
      have : 1 + (-1 / n) * v = 1 - v / n := by ring
      rw [this]; exact h1mvn
    have hp_eq : (1 / n + v) / (1 + (1 / n) * v) = (1 + n * v) / (n + v) := by
      rw [div_eq_div_iff hp1 hnv_pos.ne']
      field_simp [hn_ne]
    have hm_eq : (-1 / n + v) / (1 + (-1 / n) * v) = (-1 + n * v) / (n - v) := by
      rw [div_eq_div_iff hm1 hnmv_pos.ne']
      field_simp [hn_ne]
      ring
    have ham_sub_ap : a_m - a_p = 2 * (n ^ 2 - 1) * v / (n ^ 2 - v ^ 2) := by
      dsimp only [a_m, a_p, den]
      rw [← sub_div, div_eq_div_iff h2den hden_pos.ne']
      ring
    rw [hp_eq, hm_eq, ham_sub_ap]
    dsimp only [a_0, den]
    field_simp [hnv_pos.ne', hnmv_pos.ne', hden_pos.ne']
    ring
  have hbranch : ∀ (E E' : ℝ → ℝ) (w a : ℝ),
      E 0 = 0 → E' 0 = w →
      (∀ᶠ k in 𝓝 (0 : ℝ), HasDerivAt E (E' k) k) →
      HasDerivAt E' a 0 →
      (let P : ℝ → ℂ := fun k =>
        Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E k : ℂ)) • 1)
       P 0 = 0 ∧
       HasDerivAt P 0 0 ∧
       deriv^[2] P 0 =
         ((4 * (w - SpecialRelativity.velAdd (1 / n) v) *
           (w - SpecialRelativity.velAdd (-1 / n) v) : ℝ) : ℂ)) := by
    intro E E' w a hE0 hE'0 hEd hE'd P
    let z : ℝ → ℂ := fun k => Complex.exp (Complex.I * (k : ℂ))
    let zi : ℝ → ℂ := fun k => Complex.exp (-Complex.I * (k : ℂ))
    let lam : ℝ → ℂ := fun k => Complex.exp (Complex.I * (E k : ℂ))
    let c2 : ℝ → ℂ := fun k => ((1 - 2 * a_0 : ℝ) : ℂ) + ((1 - 2 * a_p : ℝ) : ℂ) * z k +
      ((1 - 2 * a_m : ℝ) : ℂ) * zi k
    let c1 : ℝ → ℂ := fun k => ((1 - 2 * a_0 : ℝ) : ℂ) + ((1 - 2 * a_p : ℝ) : ℂ) * zi k +
      ((1 - 2 * a_m : ℝ) : ℂ) * z k
    let c2' : ℝ → ℂ := fun k =>
      Complex.I * (((1 - 2 * a_p : ℝ) : ℂ) * z k - ((1 - 2 * a_m : ℝ) : ℂ) * zi k)
    let c1' : ℝ → ℂ := fun k =>
      Complex.I * (-((1 - 2 * a_p : ℝ) : ℂ) * zi k + ((1 - 2 * a_m : ℝ) : ℂ) * z k)
    let lam' : ℝ → ℂ := fun k => Complex.I * (E' k : ℂ) * lam k
    let P' : ℝ → ℂ := fun k =>
      -3 * lam k ^ 2 * lam' k + (c2' k * lam k ^ 2 + c2 k * (2 * lam k * lam' k)) +
        (c1' k * lam k + c1 k * lam' k)
    have hz_d : ∀ k : ℝ, HasDerivAt z (Complex.I * z k) k := fun k => by
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 k := (hasDerivAt_id' k).ofReal_comp
      refine (hid.const_mul Complex.I).cexp.congr_deriv ?_
      dsimp only [z]; ring
    have hzi_d : ∀ k : ℝ, HasDerivAt zi (-Complex.I * zi k) k := fun k => by
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 k := (hasDerivAt_id' k).ofReal_comp
      refine (hid.const_mul (-Complex.I)).cexp.congr_deriv ?_
      dsimp only [zi]; ring
    have hc2_d : ∀ k : ℝ, HasDerivAt c2 (c2' k) k := fun k => by
      have ha := (hz_d k).const_mul ((1 - 2 * a_p : ℝ) : ℂ)
      have hb := (hzi_d k).const_mul ((1 - 2 * a_m : ℝ) : ℂ)
      have hc := ((hasDerivAt_const k ((1 - 2 * a_0 : ℝ) : ℂ)).fun_add ha).fun_add hb
      refine hc.congr_deriv ?_; dsimp only [c2']; ring
    have hc1_d : ∀ k : ℝ, HasDerivAt c1 (c1' k) k := fun k => by
      have ha := (hzi_d k).const_mul ((1 - 2 * a_p : ℝ) : ℂ)
      have hb := (hz_d k).const_mul ((1 - 2 * a_m : ℝ) : ℂ)
      have hc := ((hasDerivAt_const k ((1 - 2 * a_0 : ℝ) : ℂ)).fun_add ha).fun_add hb
      refine hc.congr_deriv ?_; dsimp only [c1']; ring
    have hlam_d : ∀ᶠ k in 𝓝 (0 : ℝ), HasDerivAt lam (lam' k) k := by
      filter_upwards [hEd] with k hk
      have hc := (hk.ofReal_comp.const_mul Complex.I).cexp
      refine hc.congr_deriv ?_; dsimp only [lam', lam]; ring
    have hP_d : ∀ᶠ k in 𝓝 (0 : ℝ), HasDerivAt P (P' k) k := by
      filter_upwards [hlam_d] with k hlk
      have hl2 : HasDerivAt (fun s => lam s ^ 2) (2 * lam k * lam' k) k := by
        refine (hlk.fun_pow 2).congr_deriv ?_
        norm_num
      have hl3 : HasDerivAt (fun s => lam s ^ 3) (3 * lam k ^ 2 * lam' k) k := by
        refine (hlk.fun_pow 3).congr_deriv ?_
        norm_num
      have hterm1 := hl3.fun_neg
      have hterm2 := (hc2_d k).fun_mul hl2
      have hterm3 := (hc1_d k).fun_mul hlk
      have hall := ((hterm1.fun_add hterm2).fun_add hterm3).sub_const (1 : ℂ)
      refine hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
      · exact walk3_fresnel_charpoly hn hv (lam s)
      · dsimp only [P']; ring
    have hz0 : z 0 = 1 := by simp [z]
    have hzi0 : zi 0 = 1 := by simp [zi]
    have hlam0 : lam 0 = 1 := by simp [lam, hE0]
    have hsum_c : (a_p : ℂ) + (a_0 : ℂ) + (a_m : ℂ) = 1 := by exact_mod_cast hsum_a
    have hc20 : c2 0 = 1 := by
      dsimp only [c2]; rw [hz0, hzi0]; push_cast; linear_combination -2 * hsum_c
    have hc10 : c1 0 = 1 := by
      dsimp only [c1]; rw [hz0, hzi0]; push_cast; linear_combination -2 * hsum_c
    have hc2'0 : c2' 0 = 2 * Complex.I * ((a_m - a_p : ℝ) : ℂ) := by
      dsimp only [c2']; rw [hz0, hzi0]; push_cast; ring
    have hc1'0 : c1' 0 = -2 * Complex.I * ((a_m - a_p : ℝ) : ℂ) := by
      dsimp only [c1']; rw [hz0, hzi0]; push_cast; ring
    have hlam'0 : lam' 0 = Complex.I * (w : ℂ) := by
      dsimp only [lam']; rw [hE'0, hlam0]; ring
    have hP0 : P 0 = 0 := by
      dsimp only [P]
      rw [walk3_fresnel_charpoly hn hv (Complex.exp (Complex.I * (E 0 : ℂ)))]
      change -(lam 0 ^ 3) + c2 0 * lam 0 ^ 2 + c1 0 * lam 0 - 1 = 0
      rw [hlam0, hc20, hc10]; ring
    have hP'0 : P' 0 = 0 := by
      dsimp only [P']
      rw [hlam0, hc20, hc10, hc2'0, hc1'0, hlam'0]
      ring
    have hPd0 : HasDerivAt P 0 0 := by
      rw [← hP'0]
      exact hP_d.self_of_nhds
    have hlam_d0 : HasDerivAt lam (lam' 0) 0 := hlam_d.self_of_nhds
    have hlam'_d0 : HasDerivAt lam' (Complex.I * (a : ℂ) - (w : ℂ) ^ 2) 0 := by
      have hm := ((hE'd.ofReal_comp.const_mul Complex.I).fun_mul hlam_d0)
      refine hm.congr_deriv ?_
      rw [hlam0, hE'0, hlam'0]
      calc Complex.I * (a : ℂ) * 1 + Complex.I * (w : ℂ) * (Complex.I * (w : ℂ))
          = Complex.I * (a : ℂ) + Complex.I ^ 2 * (w : ℂ) ^ 2 := by ring
        _ = Complex.I * (a : ℂ) - (w : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    have hc2'_d0 : HasDerivAt c2' ((-2 * a_0 : ℝ) : ℂ) 0 := by
      have h := (((hz_d 0).const_mul ((1 - 2 * a_p : ℝ) : ℂ)).fun_sub
        ((hzi_d 0).const_mul ((1 - 2 * a_m : ℝ) : ℂ))).const_mul Complex.I
      refine h.congr_deriv ?_
      rw [hz0, hzi0]
      have hsc : Complex.I * (((1 - 2 * a_p : ℝ) : ℂ) * (Complex.I * 1) -
          ((1 - 2 * a_m : ℝ) : ℂ) * (-Complex.I * 1)) =
          ((-(1 - 2 * a_p) - (1 - 2 * a_m) : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hsc]
      exact_mod_cast (by linarith [hsum_a] : -(1 - 2 * a_p) - (1 - 2 * a_m) = -2 * a_0)
    have hc1'_d0 : HasDerivAt c1' ((-2 * a_0 : ℝ) : ℂ) 0 := by
      have h := ((((hzi_d 0).const_mul ((1 - 2 * a_p : ℝ) : ℂ)).fun_neg).fun_add
        ((hz_d 0).const_mul ((1 - 2 * a_m : ℝ) : ℂ))).const_mul Complex.I
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k => by
        dsimp only [c1']; ring)).congr_deriv ?_
      rw [hz0, hzi0]
      have hsc : Complex.I * (-(((1 - 2 * a_p : ℝ) : ℂ) * (-Complex.I * 1)) +
          ((1 - 2 * a_m : ℝ) : ℂ) * (Complex.I * 1)) =
          ((-(1 - 2 * a_p) - (1 - 2 * a_m) : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hsc]
      exact_mod_cast (by linarith [hsum_a] : -(1 - 2 * a_p) - (1 - 2 * a_m) = -2 * a_0)
    have hP''0 : HasDerivAt P'
        ((4 * (w - SpecialRelativity.velAdd (1 / n) v) *
          (w - SpecialRelativity.velAdd (-1 / n) v) : ℝ) : ℂ) 0 := by
      have hl2_d0 : HasDerivAt (fun s => lam s ^ 2) (2 * lam 0 * lam' 0) (0 : ℝ) := by
        refine (hlam_d0.fun_pow 2).congr_deriv ?_
        norm_num
      have ht1 := ((hl2_d0.const_mul (-3 : ℂ)).fun_mul hlam'_d0)
      have ht2 := (hc2'_d0.fun_mul hl2_d0).fun_add
        ((hc2_d 0).fun_mul ((hlam_d0.const_mul 2).fun_mul hlam'_d0))
      have ht3 := (hc1'_d0.fun_mul hlam_d0).fun_add ((hc1_d 0).fun_mul hlam'_d0)
      refine (((ht1.fun_add ht2).fun_add ht3).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      rw [hlam0, hc20, hc10, hc2'0, hc1'0, hlam'0]
      have hfac_c : ((4 * (w - SpecialRelativity.velAdd (1 / n) v) *
          (w - SpecialRelativity.velAdd (-1 / n) v) : ℝ) : ℂ) =
          4 * ((w : ℂ) ^ 2 - ((a_m - a_p : ℝ) : ℂ) * (w : ℂ) - (a_0 : ℂ)) := by
        have hf := congrArg (fun x : ℝ => (x : ℂ)) (hfac w)
        push_cast at hf ⊢
        rw [mul_assoc, ← hf]
      rw [hfac_c]
      ring_nf
      simp only [Complex.I_sq]
      push_cast; ring
    have hev : deriv P =ᶠ[𝓝 (0 : ℝ)] P' := by
      filter_upwards [hP_d] with k hk; exact hk.deriv
    have hd2 : deriv^[2] P 0 =
        ((4 * (w - SpecialRelativity.velAdd (1 / n) v) *
          (w - SpecialRelativity.velAdd (-1 / n) v) : ℝ) : ℂ) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
        Filter.EventuallyEq.deriv_eq hev, hP''0.deriv]
    exact ⟨hP0, hPd0, hd2⟩
  refine ⟨fun w => ?_, fun E E' w a hE0 hE'0 hEd hE'd hzero => ?_⟩
  · have hb := hbranch (fun k => w * k) (fun _ => w) w 0 (mul_zero w) rfl
      (Filter.Eventually.of_forall fun k => by simpa using (hasDerivAt_id' k).const_mul w)
      (hasDerivAt_const (0 : ℝ) w)
    refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
    rw [hb.2.2, Complex.ofReal_eq_zero]
    simp [mul_eq_zero, sub_eq_zero]
  · have hb := hbranch E E' w a hE0 hE'0 hEd hE'd
    have hP_ev : (fun k => Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E k : ℂ)) • 1)) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (0 : ℂ)) := hzero
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hP_ev
    have hd1_ev : deriv (fun k => Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E k : ℂ)) • 1)) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (0 : ℂ)) := by
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun q hq => ?_⟩
      have hq_ev : (fun k => Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E k : ℂ)) • 1)) =ᶠ[𝓝 q]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hq] with s hs
        exact hball hs
      rw [Filter.EventuallyEq.deriv_eq hq_ev, deriv_const]
    have hd2_0 : deriv^[2] (fun k => Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E k : ℂ)) • 1)) 0 = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
        Filter.EventuallyEq.deriv_eq hd1_ev, deriv_const]
    rw [hb.2.2] at hd2_0
    have hr := Complex.ofReal_eq_zero.mp hd2_0
    have hdw : deriv E 0 = w := by rw [← hE'0]; exact hEd.self_of_nhds.deriv
    rw [hdw]
    rcases mul_eq_zero.mp hr with h1 | h2
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num)))
    · exact Or.inr (sub_eq_zero.mp h2)


/-! ## §5. Five Clean-Crystal Headline Theorems & Axiom Checks (`CRY-069` .. `CRY-072`) -/

/-- **Headline Theorem 1 (`CRY-069` / `EIN-048`, `shape, not a result`):**
General `3D` non-spherical static Einstein constraints, multi-body Majumdar-Papapetrou
electrovacuum (`16` components), linearized static shift momentum constraint, and `864`-site
`FCC12` multi-source Poisson superposition & discrete Green energy (`2 |E|^2`).
(Honest limit: continuum `gConf3D` is decoupled from discrete `FCC12` dynamics; on the compact
`864`-site `FCC12` torus without boundary, zero-mean neutrality subtracts `mean(rho)`.) -/
theorem Static3DEinstein_ConformalHamiltonian_MajumdarPapapetrou16Comp_And_FCC12_CRY069 :
    (∀ (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) (ddN ddψ : Fin 3 → Fin 3 → ℝ),
      N ≠ 0 → ψ ≠ 0 → (∀ a b, ddN a b = ddN b a) → (∀ a b, ddψ a b = ddψ b a) →
      gConf3D N ψ * gConf3DInv N ψ = 1 ∧
      (∀ t μ ν, HasDerivAt (fun _ : ℝ => gConf3D N ψ μ ν) (dgConf3D N ψ dN dψ 0 μ ν) t) ∧
      (∀ t lam μ ν, HasDerivAt (fun _ : ℝ => gammaConf3D N ψ dN dψ lam μ ν)
        (dgammaConf3D N ψ dN dψ ddN ddψ 0 lam μ ν) t) ∧
      (∀ (N_fn ψ_fn : ℝ → ℝ) (dN_fn dψ_fn : ℝ → Fin 3 → ℝ) (s₀ : ℝ) (a : Fin 3),
        N_fn s₀ = N → ψ_fn s₀ = ψ → dN_fn s₀ = dN → dψ_fn s₀ = dψ →
        HasDerivAt N_fn (dN a) s₀ → HasDerivAt ψ_fn (dψ a) s₀ →
        (∀ j, HasDerivAt (fun s => dN_fn s j) (ddN a j) s₀) →
        (∀ j, HasDerivAt (fun s => dψ_fn s j) (ddψ a j) s₀) →
        (∀ μ ν, HasDerivAt (fun s => gConf3D (N_fn s) (ψ_fn s) μ ν)
          (dgConf3D N ψ dN dψ a.succ μ ν) s₀) ∧
        (∀ lam μ ν, HasDerivAt (fun s => gammaConf3D (N_fn s) (ψ_fn s) (dN_fn s) (dψ_fn s) lam μ ν)
          (dgammaConf3D N ψ dN dψ ddN ddψ a.succ lam μ ν) s₀)) ∧
      (∀ lam mu nu, koszul4 (gConf3DInv N ψ) (dgConf3D N ψ dN dψ) lam mu nu =
        gammaConf3D N ψ dN dψ lam mu nu) ∧
      (∀ i : Fin 3,
        einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
          (dgammaConf3D N ψ dN dψ ddN ddψ) 0 i.succ = 0 ∧
        einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
          (dgammaConf3D N ψ dN dψ ddN ddψ) i.succ 0 = 0) ∧
      einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
        (dgammaConf3D N ψ dN dψ ddN ddψ) 0 0 = -4 * N ^ 2 / ψ ^ 5 * lap3Sym ddψ) ∧
    ((∀ (U : ℝ) (dU : Fin 3 → ℝ) (ddU : Fin 3 → Fin 3 → ℝ),
      0 < U → (∀ a b, ddU a b = ddU b a) → lap3Sym ddU = 0 →
      let N := U⁻¹
      let ψ := Real.sqrt U
      let dN := dN_MP U dU
      let ddN := ddN_MP U dU ddU
      let dψ := dpsi_MP U dU
      let ddψ := ddpsi_MP U dU ddU
      let dφ := dN_MP U dU
      maxwellTEM4 (gConf3D N ψ) (gConf3DInv N ψ) (F_elec3D dφ) 0 0 =
        (1 / (8 * Real.pi)) * dot3R dφ dφ / ψ ^ 4 ∧
      (∀ μ ν : Fin 4,
        einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
          (dgammaConf3D N ψ dN dψ ddN ddψ) μ ν =
        8 * Real.pi * maxwellTEM4 (gConf3D N ψ) (gConf3DInv N ψ) (F_elec3D dφ) μ ν) ∧
      ricciScalar4 (gConf3DInv N ψ)
        (ricci4 (gammaConf3D N ψ dN dψ) (dgammaConf3D N ψ dN dψ ddN ddψ)) = 0) ∧
    (∀ (U_fn : ℝ → ℝ) (dU_fn : ℝ → Fin 3 → ℝ) (dU : Fin 3 → ℝ) (ddU : Fin 3 → Fin 3 → ℝ)
        (s₀ : ℝ) (a : Fin 3),
      0 < U_fn s₀ → dU_fn s₀ = dU → HasDerivAt U_fn (dU a) s₀ →
      (∀ j, HasDerivAt (fun s => dU_fn s j) (ddU a j) s₀) →
      HasDerivAt (fun s => (U_fn s)⁻¹) (dN_MP (U_fn s₀) dU a) s₀ ∧
      HasDerivAt (fun s => Real.sqrt (U_fn s)) (dpsi_MP (U_fn s₀) dU a) s₀ ∧
      (∀ j, HasDerivAt (fun s => dN_MP (U_fn s) (dU_fn s) j) (ddN_MP (U_fn s₀) dU ddU a j) s₀) ∧
      (∀ j, HasDerivAt (fun s => dpsi_MP (U_fn s) (dU_fn s) j) (ddpsi_MP (U_fn s₀) dU ddU a j) s₀)) ∧
    (∀ (m₁ m₂ : ℝ) (c₁ c₂ x : Fin 3 → ℝ),
      0 ≤ m₁ → 0 ≤ m₂ → x ≠ c₁ → x ≠ c₂ →
      let U := twoBodyPotential3D m₁ m₂ c₁ c₂ x
      let dU := d1TwoBody m₁ m₂ c₁ c₂ x
      let ddU := d2TwoBody m₁ m₂ c₁ c₂ x
      let N := U⁻¹
      let ψ := Real.sqrt U
      let dN := dN_MP U dU
      let ddN := ddN_MP U dU ddU
      let dψ := dpsi_MP U dU
      let ddψ := ddpsi_MP U dU ddU
      1 ≤ U ∧
      (∀ a : Fin 3,
        HasDerivAt (fun s => twoBodyPotential3D m₁ m₂ c₁ c₂ (update3 x a s)) (dU a) (x a) ∧
        ∀ b : Fin 3, HasDerivAt (fun s => d1TwoBody m₁ m₂ c₁ c₂ (update3 x a s) b) (ddU a b) (x a)) ∧
      (∀ a b, ddU a b = ddU b a) ∧
      lap3Sym ddU = 0 ∧
      (∀ μ ν : Fin 4,
        einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
          (dgammaConf3D N ψ dN dψ ddN ddψ) μ ν =
        8 * Real.pi * maxwellTEM4 (gConf3D N ψ) (gConf3DInv N ψ) (F_elec3D dN) μ ν))) ∧
    (∀ (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ α β μ ν, d2h α β μ ν = d2h β α μ ν) →
      (∀ α β μ ν, d2h α β μ ν = d2h α β ν μ) →
      (∀ β μ ν, d2h 0 β μ ν = 0) →
      ∀ i : Fin 3,
        einsteinLin1 d2h 0 i.succ =
          -(1 / 2 : ℝ) * (d2h 1 1 0 i.succ + d2h 2 2 0 i.succ + d2h 3 3 0 i.succ) +
          (1 / 2 : ℝ) * (d2h i.succ 1 0 1 + d2h i.succ 2 0 2 + d2h i.succ 3 0 3)) ∧
    ((∀ (m : ℕ) (c : Fin m → ℝ) (pts : Fin m → FCC12),
      ∑ x : FCC12, phiMultiFCC m c pts x = 0 ∧
      ∀ x : FCC12, -lapFCC (phiMultiFCC m c pts) x =
        12 * ((∑ k : Fin m, if x = pts k then c k else 0) - (∑ k : Fin m, c k) / 864)) ∧
     (∀ φ : FCC12 → ℝ,
       ∑ x : FCC12, φ x * (-lapFCC φ x) = (1 / 2 : ℝ) * ∑ x : FCC12, ∑ e : Fin 12, d0FCC φ x e ^ 2 ∧
       ∑ x : FCC12, φ x * (-lapFCC φ x) = 2 * ∑ x : FCC12, fccVertexGradEnergy φ x ∧
       0 ≤ ∑ x : FCC12, φ x * (-lapFCC φ x)) ∧
     (∀ E : Fin 3 → ℝ,
       (1 / 4 : ℝ) * ∑ e : Fin 12, (∑ i : Fin 3, (fccShiftsZ e i : ℝ) * E i) ^ 2 = 2 * dot3R E E)) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro N ψ dN dψ ddN ddψ hN hψ hddN hddψ
    refine ⟨gConf3D_mul_inv hN hψ,
      fun t μ ν => dgConf3D_hasDerivAt_0 dN dψ t μ ν,
      fun t lam μ ν => dgammaConf3D_hasDerivAt_0 dN dψ ddN ddψ t lam μ ν,
      fun N_fn ψ_fn dN_fn dψ_fn s₀ a hNeq hψeq hdNeq hdψeq hNd hψd hdNd hdψd => ?_,
      fun lam mu nu => koszul4_eq_gammaConf3D dN dψ hN hψ lam mu nu,
      (einsteinConf3D_constraints N ψ dN dψ ddN ddψ hN hψ hddN hddψ).1,
      (einsteinConf3D_constraints N ψ dN dψ ddN ddψ hN hψ hddN hddψ).2⟩
    have hN0' : N_fn s₀ ≠ 0 := by rw [hNeq]; exact hN
    have hψ0' : ψ_fn s₀ ≠ 0 := by rw [hψeq]; exact hψ
    refine ⟨fun μ ν => ?_, fun lam mu nu => ?_⟩
    · simpa [hNeq, hψeq] using dgConf3D_hasDerivAt_succ a hNd hψd μ ν
    · simpa [hNeq, hψeq] using
        dgammaConf3D_hasDerivAt_succ a hN0' hψ0' hdNeq hdψeq hNd hψd hdNd hdψd lam mu nu
  · intro U dU ddU hU hddU hlap
    have hU0 : U ≠ 0 := hU.ne'
    have hN0 : U⁻¹ ≠ 0 := inv_ne_zero hU0
    have hψ0 : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hU).ne'
    have hmp := mp_einstein_eq_maxwell dU ddU hU hddU hlap
    exact ⟨maxwellTEM4_elec3D_00 U⁻¹ (Real.sqrt U) (dN_MP U dU) hN0 hψ0, hmp.1, hmp.2⟩
  · intro U_fn dU_fn dU ddU s₀ a hU hdU0 hUd hdUd
    exact mp_chain_hasDerivAt a hU hdU0 hUd hdUd
  · intro m₁ m₂ c₁ c₂ x hm₁ hm₂ hxc₁ hxc₂
    have hne1 : (fun i => x i - c₁ i) ≠ 0 := fun h => hxc₁ (by ext i; exact sub_eq_zero.mp (congrFun h i))
    have hne2 : (fun i => x i - c₂ i) ≠ 0 := fun h => hxc₂ (by ext i; exact sub_eq_zero.mp (congrFun h i))
    have hr1_pos : 0 < rNorm3 (fun i => x i - c₁ i) :=
      Real.sqrt_pos.mpr (dot3R_self_pos_of_ne hne1)
    have hr2_pos : 0 < rNorm3 (fun i => x i - c₂ i) :=
      Real.sqrt_pos.mpr (dot3R_self_pos_of_ne hne2)
    have hU_ge1 : 1 ≤ twoBodyPotential3D m₁ m₂ c₁ c₂ x := by
      unfold twoBodyPotential3D
      have h1 : 0 ≤ m₁ / rNorm3 (fun i => x i - c₁ i) := div_nonneg hm₁ hr1_pos.le
      have h2 : 0 ≤ m₂ / rNorm3 (fun i => x i - c₂ i) := div_nonneg hm₂ hr2_pos.le
      linarith
    have hU_pos : 0 < twoBodyPotential3D m₁ m₂ c₁ c₂ x := by linarith
    have hd_all : ∀ a : Fin 3,
        HasDerivAt (fun s => twoBodyPotential3D m₁ m₂ c₁ c₂ (update3 x a s))
          (d1TwoBody m₁ m₂ c₁ c₂ x a) (x a) ∧
        ∀ b : Fin 3, HasDerivAt (fun s => d1TwoBody m₁ m₂ c₁ c₂ (update3 x a s) b)
          (d2TwoBody m₁ m₂ c₁ c₂ x a b) (x a) := by
      intro a
      obtain ⟨h1_a, h2_a, _, _⟩ := invR_vec_derivs c₁ x hxc₁ a
      obtain ⟨h1_b, h2_b, _, _⟩ := invR_vec_derivs c₂ x hxc₂ a
      refine ⟨?_, fun b => ?_⟩
      · have hsum := ((h1_a.const_mul m₁).const_add 1).fun_add (h1_b.const_mul m₂)
        refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
        · unfold twoBodyPotential3D; ring
        · unfold d1TwoBody; ring
      · exact (h2_a b).const_mul m₁ |>.fun_add ((h2_b b).const_mul m₂)
    have hsymm : ∀ a b, d2TwoBody m₁ m₂ c₁ c₂ x a b = d2TwoBody m₁ m₂ c₁ c₂ x b a := by
      intro a b
      obtain ⟨_, _, hs1, _⟩ := invR_vec_derivs c₁ x hxc₁ a
      obtain ⟨_, _, hs2, _⟩ := invR_vec_derivs c₂ x hxc₂ a
      unfold d2TwoBody; rw [hs1 b, hs2 b]
    have hlap0 : lap3Sym (d2TwoBody m₁ m₂ c₁ c₂ x) = 0 := by
      obtain ⟨_, _, _, hl1⟩ := invR_vec_derivs c₁ x hxc₁ 0
      obtain ⟨_, _, _, hl2⟩ := invR_vec_derivs c₂ x hxc₂ 0
      unfold lap3Sym d2TwoBody
      unfold lap3Sym at hl1 hl2
      linear_combination m₁ * hl1 + m₂ * hl2
    have hmp := (mp_einstein_eq_maxwell (d1TwoBody m₁ m₂ c₁ c₂ x) (d2TwoBody m₁ m₂ c₁ c₂ x)
      hU_pos hsymm hlap0).1
    exact ⟨hU_ge1, hd_all, hsymm, hlap0, hmp⟩
  · intro d2h hd2_sym hd2_mn hstat i
    exact static_shift_momentum_constraint d2h hd2_sym hd2_mn hstat i
  · refine ⟨fun m c pts => ?_, fun φ => ?_, fun E => ?_⟩
    · have hf := fcc12_multi_superposition_and_green m c pts
      exact ⟨hf.1, hf.2.1⟩
    · exact (fcc12_multi_superposition_and_green 0 0 0).2.2.1 φ
    · exact (fcc12_multi_superposition_and_green 0 0 0).2.2.2 E

/-- **Headline Theorem 2 (`CRY-070`, `shape, not a result`):**
Exact `HasDerivAt` Frechet linearization at `eps = 0` of nonlinear `4D` Koszul-Ricci-Einstein
around Minkowski `eta4`, exact equivalence to Gem #7's `einsteinOp` via `Jet2Sym4`, `16`-component
harmonic-gauge wave equation `Box hbar = -16 pi G T`, `FCC12` (`D_FCC`) sourced harmonic wave
equivalence, and boosted `O(w)` moving-source match to `SchwarzschildAndEinstein.L1Boost4`.
(Honest limit: linearized `O(eps)` theory and `O(w)` moving source; nonlinear `3+1` ADM evolution
beyond 1st order in time remains open for `CRY-143`.) -/
theorem FirstOrderEinstein_HasDerivAtLinearization_HarmonicWave_And_FCC12_CRY070 :
    (∀ (h : Matrix (Fin 4) (Fin 4) ℝ) (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ α β μ ν, d2h α β μ ν = d2h β α μ ν) →
      (∀ α β μ ν, d2h α β μ ν = d2h α β ν μ) →
      (∀ μ ν,
        (∀ ε : ℝ, (gPertEps h ε * gInvPertEps h ε) μ ν =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν -
            ε ^ 2 * (h * SpecialRelativity.eta4 * h * SpecialRelativity.eta4) μ ν) ∧
        HasDerivAt (fun ε => (gPertEps h ε * gInvPertEps h ε) μ ν) 0 0) ∧
      (∀ lam mu nu, HasDerivAt (fun ε => gammaPertEps h dh ε lam mu nu) (gammaLin1 dh lam mu nu) 0) ∧
      (∀ (h_fn : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (dh_fn : ℝ → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
          {s₀ : ℝ} (α : Fin 4),
        h_fn s₀ = h → dh_fn s₀ = dh →
        (∀ μ ν, HasDerivAt (fun s => h_fn s μ ν) (dh α μ ν) s₀) →
        (∀ a μ ν, HasDerivAt (fun s => dh_fn s a μ ν) (d2h α a μ ν) s₀) →
        ∀ ε lam mu nu,
          HasDerivAt (fun s => gammaPertEps (h_fn s) (dh_fn s) ε lam mu nu)
            (dgammaPertEps h dh d2h ε α lam mu nu) s₀) ∧
      (∀ α lam mu nu,
        HasDerivAt (fun ε => dgammaPertEps h dh d2h ε α lam mu nu) (dgammaLin1 d2h α lam mu nu) 0) ∧
      (∀ μ ν, HasDerivAt (fun ε => ricci4 (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε) μ ν)
        (ricciLin1 d2h μ ν) 0) ∧
      HasDerivAt (fun ε => ricciScalar4 (gInvPertEps h ε)
        (ricci4 (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε))) (ricciScalarLin1 d2h) 0 ∧
      (∀ μ ν, HasDerivAt (fun ε => einstein4 (gPertEps h ε) (gInvPertEps h ε)
        (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε) μ ν) (einsteinLin1 d2h μ ν) 0)) ∧
    ((∀ μ ν j, shiftJet2 μ (shiftJet2 ν j) = shiftJet2 ν (shiftJet2 μ j)) ∧
      ∀ (h : Matrix (Fin 4) (Fin 4) ℝ) (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (hd2_sym : ∀ α β μ ν, d2h α β μ ν = d2h β α μ ν)
        (_hd2_mn : ∀ α β μ ν, d2h α β μ ν = d2h α β ν μ),
      (∀ μ ν, (KKProtonStabilitySpin8PeriodicityAndBianchi.einsteinOp shiftJet2
          (jetOfPert h dh d2h hd2_sym) μ ν).val = einsteinLin1 d2h μ ν) ∧
      (∀ μ ν, einsteinLin1 d2h μ ν =
        -(1 / 2 : ℝ) * (∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν) +
        (1 / 2 : ℝ) * ((∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h μ α α ν) +
          (∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h ν α α μ) -
          SpecialRelativity.eta4 μ ν *
            ∑ β : Fin 4, SpecialRelativity.eta4 β β *
              ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h β α α β)) ∧
      ((∀ β ν : Fin 4, ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h β α α ν = 0) →
        ∀ (G : ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4),
          einsteinLin1 d2h μ ν = -(1 / 2 : ℝ) * ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν ∧
          (einsteinLin1 d2h μ ν = 8 * Real.pi * G * T μ ν ↔
            ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν = -16 * Real.pi * G * T μ ν))) ∧
    (∀ (H : Matrix (Fin 4) (Fin 4) KKProtonStabilitySpin8PeriodicityAndBianchi.SpacetimeFCC)
        (G : ℝ) (T : Matrix (Fin 4) (Fin 4) KKProtonStabilitySpin8PeriodicityAndBianchi.SpacetimeFCC),
      (∀ ν : Fin 4,
        KKProtonStabilitySpin8PeriodicityAndBianchi.divOp
          KKProtonStabilitySpin8PeriodicityAndBianchi.D_FCC
          (KKProtonStabilitySpin8PeriodicityAndBianchi.hbarV H) ν = 0) →
      ((∀ μ ν p,
        KKProtonStabilitySpin8PeriodicityAndBianchi.einsteinOp
          KKProtonStabilitySpin8PeriodicityAndBianchi.D_FCC H μ ν p = 8 * Real.pi * G * T μ ν p) ↔
       (∀ μ ν p,
        KKProtonStabilitySpin8PeriodicityAndBianchi.boxOp
          KKProtonStabilitySpin8PeriodicityAndBianchi.D_FCC
          (KKProtonStabilitySpin8PeriodicityAndBianchi.hbarV H μ ν) p = -16 * Real.pi * G * T μ ν p))) ∧
    (∀ (ρ G U : ℝ) (w : Fin 3 → ℝ) (ddU : Fin 3 → Fin 3 → ℝ),
      lap3Sym ddU = -4 * Real.pi * G * ρ →
      (∀ i : Fin 3,
        ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * T_dustStatic ρ *
          SchwarzschildAndEinstein.L1Boost4 w) 0 0 = T_movingO1 ρ w 0 0 ∧
        ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * T_dustStatic ρ *
          SchwarzschildAndEinstein.L1Boost4 w) 0 i.succ = T_movingO1 ρ w 0 i.succ ∧
        ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * T_dustStatic ρ *
          SchwarzschildAndEinstein.L1Boost4 w) i.succ 0 = T_movingO1 ρ w i.succ 0) ∧
      (4 * lap3Sym ddU = -16 * Real.pi * G * T_movingO1 ρ w 0 0 ∧
        ∀ i : Fin 3, -(4 * w i) * lap3Sym ddU = -16 * Real.pi * G * T_movingO1 ρ w 0 i.succ) ∧
      (∀ i : Fin 3,
        hbarMovingO1 U w 0 i.succ -
          (1 / 2 : ℝ) * SpecialRelativity.eta4 0 i.succ *
            (∑ α : Fin 4, SpecialRelativity.eta4 α α * hbarMovingO1 U w α α) =
          ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * SchwarzschildAndEinstein.gStaticPPN4 1 U *
            SchwarzschildAndEinstein.L1Boost4 w) 0 i.succ ∧
        ((SchwarzschildAndEinstein.L1Boost4 w)ᵀ * SchwarzschildAndEinstein.gStaticPPN4 1 U *
          SchwarzschildAndEinstein.L1Boost4 w) 0 i.succ =
          SchwarzschildAndEinstein.ppnGravitomagCoeff SchwarzschildAndEinstein.ppnGR * U * w i)) := by
  refine ⟨?_, ⟨shiftJet2_comm, fun h dh d2h hd2_sym hd2_mn => ?_⟩, ?_, ?_⟩
  · intro h dh d2h _ _
    have he := einstein4_eps_hasDerivAt h dh d2h
    refine ⟨gPertEps_mul_inv_hasDerivAt h, gammaPertEps_hasDerivAt h dh,
      fun h_fn dh_fn s₀ α hh_eq hdh_eq hh hdh ε lam mu nu => ?_,
      dgammaPertEps_eps_hasDerivAt h dh d2h, he.1, he.2.1, he.2.2⟩
    simpa [hh_eq] using dgammaPertEps_slice_hasDerivAt α hh hdh_eq hdh ε lam mu nu
  · exact ⟨fun μ ν => einsteinOp_jet2_eq_einsteinLin1 h dh d2h hd2_sym hd2_mn μ ν,
      fun μ ν => einsteinLin1_hbar_decomp d2h hd2_sym hd2_mn μ ν,
      fun hharm G T μ ν => einsteinLin1_harmonic_wave d2h hd2_sym hd2_mn hharm G T μ ν⟩
  · intro H G T hharm
    have hK := KKProtonStabilitySpin8PeriodicityAndBianchi.CommutingOperator_LinearizedEinstein_Bianchi_And_E12_l1_Weights.2.2.1.2.2.2.1
    have hbox := hK H hharm
    constructor
    · intro hE μ ν p
      have h1 := hE μ ν p
      rw [hbox μ ν] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      calc KKProtonStabilitySpin8PeriodicityAndBianchi.boxOp
            KKProtonStabilitySpin8PeriodicityAndBianchi.D_FCC
            (KKProtonStabilitySpin8PeriodicityAndBianchi.hbarV H μ ν) p
          = -2 * (-(1 / 2 : ℝ) * KKProtonStabilitySpin8PeriodicityAndBianchi.boxOp
              KKProtonStabilitySpin8PeriodicityAndBianchi.D_FCC
              (KKProtonStabilitySpin8PeriodicityAndBianchi.hbarV H μ ν) p) := by ring
        _ = -2 * (8 * Real.pi * G * T μ ν p) := by rw [h1]
        _ = -16 * Real.pi * G * T μ ν p := by ring
    · intro hB μ ν p
      have h1 := hB μ ν p
      rw [hbox μ ν]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1]; ring
  · exact moving_source_L1Boost4_match

/-- **Headline Theorem 3 (`CRY-071`, `shape, not a result`):**
Pressureless dust covariant divergence forces both mass conservation and geodesic motion;
full `1PN` two-body EIH Lagrangian `L_EIH` with translation invariance and `HasDerivAt` Noether
momentum conservation, exact `m_1 -> 0` test-mass match to isotropic Schwarzschild `L_iso_test`,
COM `1PN` reduction, direct `O(eps)` conserved `h_COM_1PN` / `E_COM_1PN` inversion
(`binet_1PN_from_E_h_hasDerivAt`) and radial ODE (`binetFirstIntegral_EIH_phi_hasDerivAt`,
rather than differentiating `L_COM_norm` in Lean), and `nu`-independent `1PN` binary
periastron advance `6 pi G (m_1 + m_2) / (a (1 - e^2))`.
(Honest limit: point-particle self-force / singular regularization is replaced by smooth dust and
the `1PN` truncated COM Lagrangian; `2PN`/`2.5PN` terms are omitted.) -/
theorem EIH_DustCovariantGeodesic_1PNLagrangian_TestMassMatch_And_NuIndepPrecession_CRY071 :
    (∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (dρ : Fin 4 → ℝ)
        (u : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ),
      (∀ a b, g a b = g b a) →
      (∀ lam a b, dg lam a b = ∑ σ : Fin 4, (Γ σ lam a * g σ b + Γ σ lam b * g a σ)) →
      (∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * u b = -1) →
      (∀ lam, ∑ a : Fin 4, ∑ b : Fin 4,
        (dg lam a b * u a * u b + g a b * du lam a * u b + g a b * u a * du lam b) = 0) →
      (∀ ν, divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν =
        divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) * u ν + ρ * accelCov4 Γ u du ν) ∧
      (∑ ν : Fin 4, uCov4 g u ν * accelCov4 Γ u du ν = 0) ∧
      (∑ ν : Fin 4, uCov4 g u ν * divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν =
        -divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du)) ∧
      ((∀ ν, divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν = 0) →
        divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) = 0 ∧
        (ρ ≠ 0 → ∀ ν, accelCov4 Γ u du ν = 0))) ∧
    ((∀ (G m₁ m₂ : ℝ) (x₁ x₂ v₁ v₂ : Fin 3 → ℝ), x₁ ≠ x₂ →
      (∀ a : Fin 3 → ℝ,
        L_EIH G m₁ m₂ (fun i => x₁ i + a i) (fun i => x₂ i + a i) v₁ v₂ = L_EIH G m₁ m₂ x₁ x₂ v₁ v₂) ∧
      (∀ i : Fin 3,
        HasDerivAt (fun s => L_EIH G m₁ m₂ (update3 x₁ i s) x₂ v₁ v₂)
          (dL_EIH_dr G m₁ m₂ (fun j => x₁ j - x₂ j) v₁ v₂ i) (x₁ i) ∧
        HasDerivAt (fun s => L_EIH G m₁ m₂ x₁ (update3 x₂ i s) v₁ v₂)
          (-dL_EIH_dr G m₁ m₂ (fun j => x₁ j - x₂ j) v₁ v₂ i) (x₂ i)) ∧
      (∀ (x₁t x₂t v₁t v₂t P₁ P₂ : ℝ → Fin 3 → ℝ),
        (∀ t i, HasDerivAt (fun s => P₁ s i) (dL_EIH_dr G m₁ m₂ (fun j => x₁t t j - x₂t t j) (v₁t t) (v₂t t) i) t ∧
                HasDerivAt (fun s => P₂ s i) (-dL_EIH_dr G m₁ m₂ (fun j => x₁t t j - x₂t t j) (v₁t t) (v₂t t) i) t) →
        ∀ t i, P₁ t i + P₂ t i = P₁ 0 i + P₂ 0 i)) ∧
    (∀ (G m₂ : ℝ) (x₁ x₂ v₁ : Fin 3 → ℝ) (U vsq : ℝ),
      (∀ m₁ : ℝ, m₁ ≠ 0 → L_EIH G m₁ m₂ x₁ x₂ v₁ 0 / m₁ = L_EIH_div_m1 G m₁ m₂ x₁ x₂ v₁ 0) ∧
      (L_EIH_div_m1 G 0 m₂ x₁ x₂ v₁ 0 =
        let U_loc := G * m₂ / rNorm3 (fun i => x₁ i - x₂ i)
        let v1sq := dot3R v₁ v₁
        (1 / 2 : ℝ) * v1sq + U_loc + (1 / 8 : ℝ) * v1sq ^ 2 +
          (3 / 2 : ℝ) * U_loc * v1sq - (1 / 2 : ℝ) * U_loc ^ 2) ∧
      L_iso_test 0 0 = 0 ∧
      HasDerivAt (fun ε => L_iso_test (ε * U) (ε * vsq)) ((1 / 2 : ℝ) * vsq + U) 0 ∧
      deriv^[2] (fun ε => L_iso_test (ε * U) (ε * vsq)) 0 =
        2 * ((1 / 8 : ℝ) * vsq ^ 2 + (3 / 2 : ℝ) * U * vsq - (1 / 2 : ℝ) * U ^ 2)) ∧
    (∀ (G m₁ m₂ : ℝ), m₁ + m₂ ≠ 0 → ∀ (r v : Fin 3 → ℝ), r ≠ 0 →
      let M := m₁ + m₂
      let μ := m₁ * m₂ / M
      let ν := m₁ * m₂ / M ^ 2
      L_EIH G m₁ m₂ ((m₂ / M) • r) ((-(m₁ / M)) • r) ((m₂ / M) • v) ((-(m₁ / M)) • v) =
        μ * L_COM_norm G M ν r v)) ∧
    ((∀ (G M ν u u' h E : ℝ), h ≠ 0 →
      h ^ 2 * (u' ^ 2 + u ^ 2) = 2 * E + 2 * G * M * u →
      let X0' := -h * ((1 / 2 : ℝ) * (1 - 3 * ν) * h ^ 2 * (u' ^ 2 + u ^ 2) + (3 + ν) * G * M * u)
      ∀ X_fn : ℝ → ℝ, X_fn 0 = h → HasDerivAt X_fn X0' 0 →
        HasDerivAt (fun eps => h_COM_1PN G M ν u u' (X_fn eps) eps) 0 0 ∧
        HasDerivAt (fun eps => E_COM_1PN G M ν u u' (X_fn eps) eps)
          (-(1 / 2 : ℝ) * (((1 - 3 * ν) * E ^ 2 + (8 - 6 * ν) * G * M * E * u +
            (6 - 3 * ν) * (G * M) ^ 2 * u ^ 2) + ν * G * M * h ^ 2 * u ^ 3)) 0 ∧
        (∀ eps : ℝ, binetFirstIntegral_EIH E h G M ν eps u u' = 0 →
          h ^ 2 * (u' ^ 2 + u ^ 2) =
            2 * E + 2 * G * M * u + eps * (((1 - 3 * ν) * E ^ 2 + (8 - 6 * ν) * G * M * E * u +
              (6 - 3 * ν) * (G * M) ^ 2 * u ^ 2) + ν * G * M * h ^ 2 * u ^ 3))) ∧
    (∀ {u u' u'' : ℝ → ℝ} (E h G M ν eps φ : ℝ),
      HasDerivAt u (u' φ) φ → HasDerivAt u' (u'' φ) φ →
      HasDerivAt (fun ψ => binetFirstIntegral_EIH E h G M ν eps (u ψ) (u' ψ))
        (2 * u' φ * (u'' φ + (1 - (6 - 3 * ν) * eps * (G * M / h) ^ 2) * u φ -
          (G * M / h ^ 2) * (1 + (4 - 3 * ν) * eps * E) -
          (3 / 2 : ℝ) * ν * eps * G * M * u φ ^ 2)) φ) ∧
    (∀ p e eps_p ν k φ : ℝ, p ≠ 0 →
      HasDerivAt (fun ψ => uEIH p e eps_p ν k ψ) (uEIH' p e eps_p ν k φ) φ ∧
      HasDerivAt (fun ψ => uEIH' p e eps_p ν k ψ) (uEIH'' p e eps_p ν k φ) φ ∧
      binetResidualEIH p e 0 ν k φ = 0 ∧
      HasDerivAt (fun ε => binetResidualEIH p e ε ν k φ) (2 * (k - 3) * (e / p) * Real.cos φ) 0 ∧
      (uEIH p 0 eps_p 0 k φ = ClassicGRKerrRNBirkhoffAndPlanckLocking.uPL p 0 (2 * eps_p) (k / 2) φ ∧
        uEIH p e 0 0 k φ = ClassicGRKerrRNBirkhoffAndPlanckLocking.uPL p e 0 (k / 2) φ ∧
        binetResidualEIH p e 0 0 k φ = ClassicGRKerrRNBirkhoffAndPlanckLocking.binetResidualPL p e 0 k φ)) ∧
    (∀ (G m₁ m₂ a e : ℝ),
      periastronAdvance1PN G m₁ m₂ a e = 6 * Real.pi * G * (m₁ + m₂) / (a * (1 - e ^ 2)) ∧
      HasDerivAt (fun eps : ℝ => 2 * Real.pi / (1 - 3 * eps)) (6 * Real.pi) 0)) := by
  refine ⟨fun g dg Γ ρ dρ u du hg hc hn hnd =>
      dust_divergence_forces_continuity_and_geodesic g dg Γ ρ dρ u du hg hc hn hnd,
    ⟨fun G m₁ m₂ x₁ x₂ v₁ v₂ hx => L_EIH_translation_and_noether G m₁ m₂ x₁ x₂ v₁ v₂ hx,
     fun G m₂ x₁ x₂ v₁ U vsq => L_EIH_test_mass_iso_match G m₂ x₁ x₂ v₁ U vsq,
     fun G m₁ m₂ hm r v hr => L_EIH_COM_and_Binet G m₁ m₂ hm r v hr⟩,
    ⟨fun G M ν u u' h E hh h0 X_fn hX0 hXd =>
        binet_1PN_from_E_h_hasDerivAt G M ν u u' h E hh h0 X_fn hX0 hXd,
     fun E h G M ν eps φ hu hu' => binetFirstIntegral_EIH_phi_hasDerivAt E h G M ν eps φ hu hu',
     fun p e eps_p ν k φ hp => ?_,
     fun G m₁ m₂ a e => ?_⟩⟩
  · have hu := uEIH_phi_and_secular_iff p e eps_p ν k φ hp
    refine ⟨hu.1.1, hu.1.2, hu.2.1, hu.2.2, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold uEIH ClassicGRKerrRNBirkhoffAndPlanckLocking.uPL; ring
    · unfold uEIH ClassicGRKerrRNBirkhoffAndPlanckLocking.uPL
      simp only [mul_zero, sub_zero, one_mul]; ring
    · simp [binetResidualEIH, uEIH, uEIH'', ClassicGRKerrRNBirkhoffAndPlanckLocking.binetResidualPL,
        ClassicGRKerrRNBirkhoffAndPlanckLocking.uPL, ClassicGRKerrRNBirkhoffAndPlanckLocking.uPL'']
  · refine ⟨rfl, ?_⟩
    have hid0 : HasDerivAt (fun eps : ℝ => eps) 1 0 := hasDerivAt_id' 0
    have hq := (hasDerivAt_const (0 : ℝ) (2 * Real.pi)).fun_div
      ((hid0.const_mul 3).const_sub 1) (by norm_num)
    refine hq.congr_deriv ?_; ring

/-- **Headline Theorem 4 (`CRY-072`, `shape, not a result`):**
Optical Fresnel drag (`SpecialRelativity.velAdd (1/n) v` and exact Gordon null-cone identity),
gravitomagnetic `L1Boost4` drag matching Gordon `n = 1 + 2 U` at `O(U w)` with exact `O(U^2 w)` split,
and unitary `3`-state moving-medium walk `U_walk3_Fresnel` generalizing `U_walk3` with exact
IVT eigenstate existence and `k -> 0` `deriv^[2]` dispersion matching `SpecialRelativity.velAdd (1/n) v`.
(Honest limit: `L1Boost4` is strictly `O(w)`, and `U_walk3_Fresnel` puts `(n, v)` directly into
its Householder coin rather than deriving `n` from microscopic scattering.) -/
theorem FresnelDrag_GordonMetric_GravitomagneticL1Boost_And_UnitaryWalk3_CRY072 :
    (∀ n v : ℝ, n ≠ 0 → |v| < 1 → 1 + v / n ≠ 0 →
      HasDerivAt (fun x => SpecialRelativity.velAdd (1 / n) x) (1 - 1 / n ^ 2) 0 ∧
      SpecialRelativity.velAdd (1 / n) v - (1 / n + (1 - 1 / n ^ 2) * v) =
        -(v ^ 2 * (n ^ 2 - 1) / (n ^ 2 * (n + v))) ∧
      ((![(1 : ℝ), SpecialRelativity.velAdd (1 / n) v, 0, 0]) ⬝ᵥ
        (gGordon n (uMedium4 v) *ᵥ ![(1 : ℝ), SpecialRelativity.velAdd (1 / n) v, 0, 0])) = 0) ∧
    (∀ U : ℝ, 0 ≤ U → U < 1 / 2 →
      (∀ w : ℝ, |w| < 1 →
        0 < 1 + 2 * U - (1 - 2 * U) * w ^ 2 ∧
        (![(1 : ℝ), cPlusBoostedPPN U w, 0, 0]) ⬝ᵥ
          (((SchwarzschildAndEinstein.L1Boost4 ![w, 0, 0])ᵀ *
            SchwarzschildAndEinstein.gStaticPPN4 1 U *
            SchwarzschildAndEinstein.L1Boost4 ![w, 0, 0]) *ᵥ
            ![(1 : ℝ), cPlusBoostedPPN U w, 0, 0]) = 0) ∧
      HasDerivAt (fun w => cPlusBoostedPPN U w) (4 * U / (1 + 2 * U)) (0 : ℝ) ∧
      HasDerivAt (fun x : ℝ => 4 * x / (1 + 2 * x)) (4 : ℝ) (0 : ℝ) ∧
      HasDerivAt (fun x : ℝ => 1 - 1 / (1 + 2 * x) ^ 2) (4 : ℝ) (0 : ℝ) ∧
      4 * U / (1 + 2 * U) - (1 - 1 / (1 + 2 * U) ^ 2) = 4 * U ^ 2 / (1 + 2 * U) ^ 2 ∧
      HasDerivAt (fun w => SpecialRelativity.velAdd (Real.sqrt ((1 - 2 * U) / (1 + 2 * U))) w)
        (4 * U / (1 + 2 * U)) 0) ∧
    (∀ n v k : ℝ, 1 ≤ n → |v| < 1 / n →
      (coinFresnel n 0 = HorizonInversionAndLatticeTurnaround.coinE1 (1 / n) ∧
        U_walk3_Fresnel n 0 k = HorizonInversionAndLatticeTurnaround.U_walk3 (1 / n) k) ∧
      ((coinFresnel n v)ᵀ = coinFresnel n v ∧
        (coinFresnel n v)ᵀ * coinFresnel n v = 1 ∧
        coinFresnel n v * (coinFresnel n v)ᵀ = 1 ∧
        (coinFresnel n v).det = -1 ∧
        (U_walk3_Fresnel n v k)ᴴ * U_walk3_Fresnel n v k = 1 ∧
        U_walk3_Fresnel n v k * (U_walk3_Fresnel n v k)ᴴ = 1 ∧
        ∀ ψ : Fin 3 → ℂ,
          ∑ i : Fin 3, ‖(U_walk3_Fresnel n v k *ᵥ ψ) i‖ ^ 2 = ∑ i : Fin 3, ‖ψ i‖ ^ 2) ∧
      (∀ E : ℝ, Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E : ℂ)) • 1) = 0 ↔
        fresnelDispReal n v k E = 0) ∧
      (1 < n → 0 < k → k < Real.pi →
        (∃ E_plus ∈ Set.Ioo 0 k,
          Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E_plus : ℂ)) • 1) = 0) ∧
        (∃ E_minus ∈ Set.Ioo (-k) 0,
          Matrix.det (U_walk3_Fresnel n v k - Complex.exp (Complex.I * (E_minus : ℂ)) • 1) = 0)) ∧
      (∀ w : ℝ,
        let P_lin : ℝ → ℂ := fun q =>
          Matrix.det (U_walk3_Fresnel n v q - Complex.exp (Complex.I * ((w * q : ℝ) : ℂ)) • 1)
        P_lin 0 = 0 ∧ HasDerivAt P_lin 0 0 ∧
        (deriv^[2] P_lin 0 = 0 ↔
          w = SpecialRelativity.velAdd (1 / n) v ∨ w = SpecialRelativity.velAdd (-1 / n) v)) ∧
      (∀ (E E' : ℝ → ℝ) (w a : ℝ),
        E 0 = 0 → E' 0 = w →
        (∀ᶠ q in 𝓝 (0 : ℝ), HasDerivAt E (E' q) q) → HasDerivAt E' a 0 →
        (∀ᶠ q in 𝓝 (0 : ℝ),
          Matrix.det (U_walk3_Fresnel n v q - Complex.exp (Complex.I * (E q : ℂ)) • 1) = 0) →
        deriv E 0 = SpecialRelativity.velAdd (1 / n) v ∨
        deriv E 0 = SpecialRelativity.velAdd (-1 / n) v)) := by
  refine ⟨fun n v hn hv hvn => velAdd_fresnel_deriv_and_gordon hn hv hvn,
    fun U hU0 hUlt => boosted_ppn_null_exact_and_deriv hU0 hUlt,
    fun n v k hn hv => ?_⟩
  have h0 := coinFresnel_at_zero hn
  have ho := coinFresnel_orthog_and_unitary (k := k) hn hv
  have hd := fresnelDispReal_equiv_and_roots (k := k) hn hv
  have hgv := walk3_fresnel_k0_group_velocity hn hv
  refine ⟨⟨h0.1, h0.2 k⟩, ho, fun E => (hd.1 E).2, hd.2, fun w => ?_, hgv.2⟩
  have hw := hgv.1 w
  exact ⟨hw.1, hw.2.1, hw.2.2.2⟩

/-- **Bundled Master Theorem (`CRY-069`, `CRY-070`, `CRY-071`, `CRY-072`, `shape, not a result`):**
Packages all four Einstein-in-time clean-crystal theorems into a single public conjunction. -/
theorem Static3DEinstein_LinearizedEIH_And_FresnelDrag_master :
    ((∀ (N ψ : ℝ) (dN dψ : Fin 3 → ℝ) (ddN ddψ : Fin 3 → Fin 3 → ℝ),
      N ≠ 0 → ψ ≠ 0 → (∀ a b, ddN a b = ddN b a) → (∀ a b, ddψ a b = ddψ b a) →
      (∀ i : Fin 3,
        einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
          (dgammaConf3D N ψ dN dψ ddN ddψ) 0 i.succ = 0) ∧
      einstein4 (gConf3D N ψ) (gConf3DInv N ψ) (gammaConf3D N ψ dN dψ)
        (dgammaConf3D N ψ dN dψ ddN ddψ) 0 0 = -4 * N ^ 2 / ψ ^ 5 * lap3Sym ddψ) ∧
     (∀ (U : ℝ) (dU : Fin 3 → ℝ) (ddU : Fin 3 → Fin 3 → ℝ),
      0 < U → (∀ a b, ddU a b = ddU b a) → lap3Sym ddU = 0 →
      ∀ μ ν : Fin 4,
        einstein4 (gConf3D U⁻¹ (Real.sqrt U)) (gConf3DInv U⁻¹ (Real.sqrt U))
          (gammaConf3D U⁻¹ (Real.sqrt U) (dN_MP U dU) (dpsi_MP U dU))
          (dgammaConf3D U⁻¹ (Real.sqrt U) (dN_MP U dU) (dpsi_MP U dU)
            (ddN_MP U dU ddU) (ddpsi_MP U dU ddU)) μ ν =
        8 * Real.pi * maxwellTEM4 (gConf3D U⁻¹ (Real.sqrt U)) (gConf3DInv U⁻¹ (Real.sqrt U))
          (F_elec3D (dN_MP U dU)) μ ν)) ∧
    (∀ (h : Matrix (Fin 4) (Fin 4) ℝ) (dh : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (d2h : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (hd2_sym : ∀ α β μ ν, d2h α β μ ν = d2h β α μ ν)
        (_hd2_mn : ∀ α β μ ν, d2h α β μ ν = d2h α β ν μ),
      (∀ μ ν, HasDerivAt (fun ε => einstein4 (gPertEps h ε) (gInvPertEps h ε)
        (gammaPertEps h dh ε) (dgammaPertEps h dh d2h ε) μ ν) (einsteinLin1 d2h μ ν) 0) ∧
      (∀ μ ν, (KKProtonStabilitySpin8PeriodicityAndBianchi.einsteinOp shiftJet2
        (jetOfPert h dh d2h hd2_sym) μ ν).val = einsteinLin1 d2h μ ν) ∧
      ((∀ β ν : Fin 4, ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h β α α ν = 0) →
        ∀ (G : ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4),
          einsteinLin1 d2h μ ν = 8 * Real.pi * G * T μ ν ↔
            ∑ α : Fin 4, SpecialRelativity.eta4 α α * d2hbar d2h α α μ ν = -16 * Real.pi * G * T μ ν)) ∧
    ((∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (dρ : Fin 4 → ℝ)
        (u : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ),
      (∀ a b, g a b = g b a) →
      (∀ lam a b, dg lam a b = ∑ σ : Fin 4, (Γ σ lam a * g σ b + Γ σ lam b * g a σ)) →
      (∑ a : Fin 4, ∑ b : Fin 4, g a b * u a * u b = -1) →
      (∀ lam, ∑ a : Fin 4, ∑ b : Fin 4,
        (dg lam a b * u a * u b + g a b * du lam a * u b + g a b * u a * du lam b) = 0) →
      (∀ ν, divCov2Up4 Γ (T_dust4 ρ u) (dT_dust4 ρ dρ u du) ν = 0) →
      divCovVec4 Γ (ρ • u) (dJ_dust4 ρ dρ u du) = 0 ∧
      (ρ ≠ 0 → ∀ ν, accelCov4 Γ u du ν = 0)) ∧
     (∀ p e ν k φ : ℝ, p ≠ 0 →
      HasDerivAt (fun ε => binetResidualEIH p e ε ν k φ) (2 * (k - 3) * (e / p) * Real.cos φ) 0) ∧
     (∀ G m₁ m₂ a e : ℝ,
      periastronAdvance1PN G m₁ m₂ a e = 6 * Real.pi * G * (m₁ + m₂) / (a * (1 - e ^ 2)))) ∧
    (∀ n v k : ℝ, 1 ≤ n → |v| < 1 / n →
      HasDerivAt (fun x => SpecialRelativity.velAdd (1 / n) x) (1 - 1 / n ^ 2) 0 ∧
      ((![(1 : ℝ), SpecialRelativity.velAdd (1 / n) v, 0, 0]) ⬝ᵥ
        (gGordon n (uMedium4 v) *ᵥ ![(1 : ℝ), SpecialRelativity.velAdd (1 / n) v, 0, 0])) = 0 ∧
      (U_walk3_Fresnel n v k)ᴴ * U_walk3_Fresnel n v k = 1 ∧
      ∀ w : ℝ,
        deriv^[2] (fun q =>
          Matrix.det (U_walk3_Fresnel n v q - Complex.exp (Complex.I * ((w * q : ℝ) : ℂ)) • 1)) 0 = 0 ↔
          w = SpecialRelativity.velAdd (1 / n) v ∨ w = SpecialRelativity.velAdd (-1 / n) v) := by
  have h1 := Static3DEinstein_ConformalHamiltonian_MajumdarPapapetrou16Comp_And_FCC12_CRY069
  have h2 := FirstOrderEinstein_HasDerivAtLinearization_HarmonicWave_And_FCC12_CRY070
  have h3 := EIH_DustCovariantGeodesic_1PNLagrangian_TestMassMatch_And_NuIndepPrecession_CRY071
  have h4 := FresnelDrag_GordonMetric_GravitomagneticL1Boost_And_UnitaryWalk3_CRY072
  refine ⟨⟨fun N ψ dN dψ ddN ddψ hN hψ hdn hdp => ?_, fun U dU ddU hU hddU hlap => ?_⟩,
    fun h dh d2h hs hm => ?_, ⟨fun g dg Γ ρ dρ u du hg hc hn hnd hd => ?_,
      fun p e ν k φ hp => ?_, fun G m₁ m₂ a e => rfl⟩,
    fun n v k hn hv => ?_⟩
  · have h1a := h1.1 N ψ dN dψ ddN ddψ hN hψ hdn hdp
    exact ⟨fun i => (h1a.2.2.2.2.2.1 i).1, h1a.2.2.2.2.2.2⟩
  · exact (h1.2.1.1 U dU ddU hU hddU hlap).2.1
  · have h2a := h2.1 h dh d2h hs hm
    have h2b := h2.2.1.2 h dh d2h hs hm
    exact ⟨h2a.2.2.2.2.2.2, h2b.1, fun hharm G T μ ν => (h2b.2.2 hharm G T μ ν).2⟩
  · exact (h3.1 g dg Γ ρ dρ u du hg hc hn hnd).2.2.2 hd
  · exact (h3.2.2.2.2.1 p e 0 ν k φ hp).2.2.2.1
  · have hn0 : 0 < n := by linarith
    have h1n_le : 1 / n ≤ 1 := div_le_one_of_le₀ hn hn0.le
    have hnv : 0 < n + v := by linarith [h1n_le, (abs_lt.mp hv).1]
    have hvn_ne : 1 + v / n ≠ 0 := by
      rw [show 1 + v / n = (n + v) / n by field_simp [hn0.ne']]
      exact (div_pos hnv hn0).ne'
    have h4a := h4.1 n v hn0.ne' (lt_of_lt_of_le hv (div_le_one_of_le₀ hn hn0.le)) hvn_ne
    have h4c := h4.2.2 n v k hn hv
    exact ⟨h4a.1, h4a.2.2, h4c.2.1.2.2.2.2.1, fun w => (h4c.2.2.2.2.1 w).2.2⟩

#print axioms Static3DEinstein_ConformalHamiltonian_MajumdarPapapetrou16Comp_And_FCC12_CRY069
#print axioms FirstOrderEinstein_HasDerivAtLinearization_HarmonicWave_And_FCC12_CRY070
#print axioms EIH_DustCovariantGeodesic_1PNLagrangian_TestMassMatch_And_NuIndepPrecession_CRY071
#print axioms FresnelDrag_GordonMetric_GravitomagneticL1Boost_And_UnitaryWalk3_CRY072
#print axioms Static3DEinstein_LinearizedEIH_And_FresnelDrag_master

end Reached.Static3DEinsteinLinearizedEIHAndFresnelDrag
