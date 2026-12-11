import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.StandardModelBase
import Physics.Particles.ThreeGenerations
import Reached.DiscreteCosmology
import Physics.Gravity.E10KasnerBilliard

/-!
# `E_{10}` Symmetric `(126bar, 10)` Yukawa & Georgi-Jarlskog `-3`, Unimodular `FCC12` Vacuum-Energy Decoupling, and `P_F` / `D_8` Peterson Supertrace Parity Dichotomy

**Records:** CRY-134, CRY-157, CRY-464
**Shows:**
- **Unimodular `4 x 4` FLRW, Bianchi `Lambda_int`, `864`-Site `FCC12` Zero-Mean Decoupling, and `E_{10}` `SL(10)` Tracelessness (`W3-3`, `CRY-134`):**
- Exact unimodular FLRW metric `g_U = diag(-a^{-6}, a^2, a^2, a^2)` with `det(g_U) = -1`, inverse `g_UInv`, `HasDerivAt` metric/connection derivatives, Koszul Christoffel symbols, and explicit `R^U_{mu nu}`, `R^U`, and trace-free `G_tf` components for all `a != 0` in unimodular time.
- Universal trace-free Einstein `G_tf(g, R, Rsc) = R - (1/4) Rsc * g` and stress `T_tf(g, T, Ttr) = T - (1/4) Ttr * g` strict invariance under vacuum shifts `T -> T - rho_vac * g`, `Ttr -> Ttr - 4 * rho_vac` (`0` exact residual for ALL `rho_vac : R`).
- Contracted Bianchi emergence of the integration constant `Lambda_int` on cosmic-time `DiscreteCosmology.gFLRW4` `(a, a', a'', rho, P)`: the trace-free equation `a''/a - (a'/a)^2 = -4 pi G (rho + P)` plus fluid continuity `(rho a^3)' = -P (a^3)'` implies `(3 (a'/a)^2 - 8 pi G rho)' = 0`, so `3 (a'/a)^2 - 8 pi G rho =.
- `864`-site `FCC12` zero-mean decoupling: `lapFCC (phi + c) = lapFCC phi`, `meanFCC (rho + c) = meanFCC rho + c`, `sum_x (rho x - meanFCC rho) = 0`, and zero-mean source invariance `(rho x + c) - meanFCC (rho + c) = rho x - meanFCC rho`.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DarkEnergyHiggsGenerationsAndQuantumDarwinism, Reached/E10Symmetric126YukawaAndPetersonSupertrace] is a top-down target specification (continuum GR/QFT/thermo template or.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DarkEnergyHiggsGenerationsAndQuantumDarwinism, Reached/E10Symmetric126YukawaAndPetersonSupertrace, Reached/NonDegenerateDTFlavorNoGoAndUnitaryPageCurve,.
**Rests on:** none (mathematics only)
-/

namespace Reached.E10Symmetric126YukawaAndPetersonSupertrace

open Physics.SpaceTime Physics.Gravity Physics.Particles

open Matrix BigOperators Filter Topology Set
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Billiard.Ten
open Physics.Particles.EdgeAxes
open Physics.Tick.HalfDayWeakpair
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Billiard.WebMotion
open Physics.Stack.Weil16
open Physics.Stack.RecurrenceAndLadder
open Physics.Billiard.ChiralCliffordAndKasner
open Physics.SpaceTime.Core
open Reached.CoulombAndPeierls
open Reached.DiscreteMaxwellFCC
open Physics.Particles.StandardModelBase
open Physics.Particles.ThreeGenerations
open Reached.DiscreteCosmology
open Physics.Gravity.E10KasnerBilliard

/-! ## §0 Shared Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma fin10_cases (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
    i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  fin_cases i <;> simp

private lemma eq_const_of_hasDerivAt_zero (f : ℝ → ℝ) (hf : ∀ t : ℝ, HasDerivAt f 0 t) :
    ∀ t1 t2 : ℝ, f t1 = f t2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hlt : ∀ a b : ℝ, a < b → f a = f b := by
    intro a b hab
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hcont.continuousOn
      (fun t _ => hf t)
    have hdiff : f b - f a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  intro t1 t2
  rcases lt_trichotomy t1 t2 with h | rfl | h
  · exact hlt t1 t2 h
  · rfl
  · exact (hlt t2 t1 h).symm

private lemma foldl_sE_toFun_loc (n : ℕ) :
    ∀ (steps : List (Fin n)) (l : List ℤ),
      steps.foldl (fun u k => sE n k u) (toFun (k := n) l) =
        toFun (k := n) (steps.foldl (fun acc k => reflL (cartanE n) k acc) l)
  | [], _ => rfl
  | k :: ks, l => by
      simp only [List.foldl_cons]
      rw [sE_eq_refl, ← toFun_reflL (cartanE n) k l]
      exact foldl_sE_toFun_loc n ks (reflL (cartanE n) k l)

private lemma isRoot_of_foldl_refl_loc (n : ℕ) :
    ∀ (steps : List (Fin n)) (v : Fin n → ℤ) (t : Fin n),
      steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) v = Pi.single t 1 →
      IsRoot (cartanE n) v
  | [], v, t, h => by
      simp only [List.foldl_nil] at h
      rw [h]
      exact IsRoot.simple t
  | k :: ks, v, t, h => by
      simp only [List.foldl_cons] at h
      have ih := isRoot_of_foldl_refl_loc n ks (Physics.E8.Storeys.refl (cartanE n) k v) t h
      have hrefl := IsRoot.refl (M := cartanE n) k ih
      rwa [Ten.refl_refl (cartanE n) (cartanE_diag n) k v] at hrefl

private theorem isRoot_of_reflL_descent_loc (n : ℕ) (v : Fin n → ℤ) (vl : List ℤ)
    (hvl : toFun (k := n) vl = v) (steps : List (Fin n)) (t : Fin n)
    (hdesc : steps.foldl (fun l k => reflL (cartanE n) k l) vl = unitL n t) :
    IsRoot (cartanE n) v ∧ steps.foldl (fun u k => sE n k u) v = eVec n t := by
  have hfold : steps.foldl (fun u k => sE n k u) v = eVec n t := by
    rw [← hvl, foldl_sE_toFun_loc, hdesc, toFun_unitL]
    rfl
  have hfold_refl : steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) v = Pi.single t 1 := by
    have hfun : (fun u k => sE n k u) = (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) := by
      funext u k; exact sE_eq_refl n k u
    rwa [← hfun]
  exact ⟨isRoot_of_foldl_refl_loc n steps v t hfold_refl, hfold⟩

private lemma isRoot_of_foldl_refl_target (n : ℕ) (r : Fin n → ℤ) (hr : IsRoot (cartanE n) r) :
    ∀ (steps : List (Fin n)) (v : Fin n → ℤ),
      steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) v = r →
      IsRoot (cartanE n) v
  | [], v, h => by simp only [List.foldl_nil] at h; rwa [h]
  | k :: ks, v, h => by
      simp only [List.foldl_cons] at h
      have ih := isRoot_of_foldl_refl_target n r hr ks (Physics.E8.Storeys.refl (cartanE n) k v) h
      have hrefl := IsRoot.refl (M := cartanE n) k ih
      rwa [Ten.refl_refl (cartanE n) (cartanE_diag n) k v] at hrefl

private theorem isRoot_of_reflL_descent_to (n : ℕ) (v r : Fin n → ℤ) (hr : IsRoot (cartanE n) r)
    (vl rl : List ℤ) (hvl : toFun (k := n) vl = v) (hrl : toFun (k := n) rl = r)
    (steps : List (Fin n)) (hdesc : steps.foldl (fun l k => reflL (cartanE n) k l) vl = rl) :
    IsRoot (cartanE n) v := by
  have hfold : steps.foldl (fun u k => sE n k u) v = r := by
    rw [← hvl, foldl_sE_toFun_loc, hdesc, hrl]
  have hfold_refl : steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) v = r := by
    have hfun : (fun u k => sE n k u) = (fun u k => Physics.E8.Storeys.refl (cartanE n) k u) := by
      funext u k; exact sE_eq_refl n k u
    rwa [← hfun]
  exact isRoot_of_foldl_refl_target n r hr steps v hfold_refl

private lemma fin8_sum_pow_gen {α R : Type*} [Fintype α] [CommRing R] (f : α → R) :
    ∀ (d : ℕ), (∑ i : α, f i) ^ d = ∑ idx : Fin d → α, ∏ r : Fin d, f (idx r)
  | 0 => by simp
  | d + 1 => by
      rw [pow_succ', fin8_sum_pow_gen f d, Finset.sum_mul_sum]
      rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => α)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]


/-! ## §1 Unimodular `4 x 4` FLRW, Bianchi `Lambda_int`, `FCC12` Zero-Mean Decoupling, & `E_{10}` `SL(10)` (`W3-3`, `CRY-134`) -/

/-- Unimodular flat `4 x 4` FLRW metric `g_U = diag(-a^{-6}, a^2, a^2, a^2)`. -/
noncomputable def gFLRW_U (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(a ^ 6)⁻¹, a ^ 2, a ^ 2, a ^ 2]

/-- Inverse unimodular FLRW metric `g_U^{-1} = diag(-a^6, a^{-2}, a^{-2}, a^{-2})`. -/
noncomputable def gFLRW_UInv (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(a ^ 6), (a ^ 2)⁻¹, (a ^ 2)⁻¹, (a ^ 2)⁻¹]

/-- Coordinate derivatives `d_mu (g_U)_{alpha beta}` (nonzero only for `mu = 0`). -/
noncomputable def dgFLRW_U (a a' : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.diagonal ![6 * a' / a ^ 7, 2 * a * a', 2 * a * a', 2 * a * a']
  | 1 => 0
  | 2 => 0
  | 3 => 0

/-- Explicit unimodular FLRW Christoffel symbols (`Gamma^0_{00} = -3 a'/a`, `Gamma^0_{ii} = a^7 a'`,
`Gamma^i_{0i} = Gamma^i_{i0} = a'/a`). -/
noncomputable def gammaFLRW_U (a a' : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.diagonal ![-3 * a' / a, a ^ 7 * a', a ^ 7 * a', a ^ 7 * a']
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

/-- Coordinate derivatives `d_alpha Gamma^lam_{mu nu}` of the unimodular FLRW connection. -/
noncomputable def dgammaFLRW_U (a a' a'' : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => Matrix.diagonal
      ![-3 * (a'' * a - a' ^ 2) / a ^ 2, 7 * a ^ 6 * a' ^ 2 + a ^ 7 * a'',
        7 * a ^ 6 * a' ^ 2 + a ^ 7 * a'', 7 * a ^ 6 * a' ^ 2 + a ^ 7 * a'']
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

/-- Trace-free Einstein tensor `G_tf(g, R, Rsc) = R - (1/4) Rsc * g`. -/
noncomputable def G_tf (g R : Matrix (Fin 4) (Fin 4) ℝ) (Rsc : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  R - ((1 / 4 : ℝ) * Rsc) • g

/-- Trace-free stress-energy tensor `T_tf(g, T, Ttr) = T - (1/4) Ttr * g`. -/
noncomputable def T_tf (g T : Matrix (Fin 4) (Fin 4) ℝ) (Ttr : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  T - ((1 / 4 : ℝ) * Ttr) • g

/-- `4D` metric contraction trace `sum_{mu, nu} g^{mu nu} M_{mu nu}`. -/
noncomputable def tensorTrace4 (gInv M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ mu : Fin 4, ∑ nu : Fin 4, gInv mu nu * M mu nu

/-- Exact unimodular determinant `det(g_U) = -1` and inverse `g_U * g_UInv = 1` for all `a != 0`. -/
theorem gFLRW_U_det_and_inv (a : ℝ) (ha : a ≠ 0) :
    (gFLRW_U a).det = -1 ∧ gFLRW_U a * gFLRW_UInv a = 1 := by
  refine ⟨?_, ?_⟩
  · simp [gFLRW_U, Matrix.det_diagonal, Fin.prod_univ_four]
    field_simp [ha]
  · ext i j
    simp only [gFLRW_U, gFLRW_UInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [ha]

private lemma gFLRW_U_hasDerivAt_t {a a' : ℝ → ℝ} {t : ℝ} (ha0 : a t ≠ 0)
    (ha : HasDerivAt a (a' t) t) (mu nu : Fin 4) :
    HasDerivAt (fun s => gFLRW_U (a s) mu nu) (dgFLRW_U (a t) (a' t) 0 mu nu) t := by
  have ha6_0 : a t ^ 6 ≠ 0 := pow_ne_zero 6 ha0
  have hd00 : HasDerivAt (fun s => -(a s ^ 6)⁻¹) (6 * a' t / a t ^ 7) t := by
    have hp6 : HasDerivAt (fun s => a s ^ 6) (6 * a t ^ 5 * a' t) t := by
      refine (ha.fun_pow 6).congr_deriv ?_; ring
    have hinv := (hp6.fun_inv ha6_0).fun_neg
    refine hinv.congr_deriv ?_
    field_simp [ha0]
  have hd2 : HasDerivAt (fun s => a s ^ 2) (2 * a t * a' t) t := by
    refine (ha.fun_pow 2).congr_deriv ?_; ring
  fin_cases mu <;> fin_cases nu <;>
    simp [gFLRW_U, dgFLRW_U] <;>
    try exact hasDerivAt_const t _
  · exact hd00
  · exact hd2
  · exact hd2
  · exact hd2

private lemma koszulFLRW_U_eq_gamma {a a' : ℝ} (ha : a ≠ 0) (lam mu nu : Fin 4) :
    koszulFLRW4 (gFLRW_UInv a) (dgFLRW_U a a') lam mu nu = gammaFLRW_U a a' lam mu nu := by
  fin_cases lam
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulFLRW4, Fin.sum_univ_four, gFLRW_UInv, dgFLRW_U, gammaFLRW_U]
    all_goals (field_simp [ha]; try ring)
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulFLRW4, Fin.sum_univ_four, gFLRW_UInv, dgFLRW_U, gammaFLRW_U]
    all_goals field_simp [ha]
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulFLRW4, Fin.sum_univ_four, gFLRW_UInv, dgFLRW_U, gammaFLRW_U]
    all_goals field_simp [ha]
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulFLRW4, Fin.sum_univ_four, gFLRW_UInv, dgFLRW_U, gammaFLRW_U]
    all_goals field_simp [ha]

private lemma gammaFLRW_U_hasDerivAt_t {a a' a'' : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (ha' : HasDerivAt a' (a'' t) t)
    (ha0 : a t ≠ 0) (lam mu nu : Fin 4) :
    HasDerivAt (fun s => gammaFLRW_U (a s) (a' s) lam mu nu)
      (dgammaFLRW_U (a t) (a' t) (a'' t) 0 lam mu nu) t := by
  have hi0i : HasDerivAt (fun s => a' s / a s) ((a'' t * a t - a' t ^ 2) / a t ^ 2) t := by
    refine (ha'.fun_div ha ha0).congr_deriv ?_; ring
  have h000 : HasDerivAt (fun s => -(3 * a' s) / a s) (-(3 * (a'' t * a t - a' t ^ 2)) / a t ^ 2) t := by
    have hfun : (fun s => -(3 * a' s) / a s) = fun s => (-3 : ℝ) * (a' s / a s) := by
      ext s; ring
    rw [hfun]
    refine (hi0i.const_mul (-3)).congr_deriv ?_; ring
  have h0ii : HasDerivAt (fun s => a s ^ 7 * a' s) (7 * a t ^ 6 * a' t ^ 2 + a t ^ 7 * a'' t) t := by
    have hp7 : HasDerivAt (fun s => a s ^ 7) (7 * a t ^ 6 * a' t) t := by
      refine (ha.fun_pow 7).congr_deriv ?_; ring
    refine (hp7.fun_mul ha').congr_deriv ?_; ring
  fin_cases lam
  · fin_cases mu <;> fin_cases nu <;> simp [gammaFLRW_U, dgammaFLRW_U] <;>
      try exact hasDerivAt_const t _
    · exact h000
    · exact h0ii
    · exact h0ii
    · exact h0ii
  · fin_cases mu <;> fin_cases nu <;> simp [gammaFLRW_U, dgammaFLRW_U] <;>
      try exact hasDerivAt_const t _
    · exact hi0i
    · exact hi0i
  · fin_cases mu <;> fin_cases nu <;> simp [gammaFLRW_U, dgammaFLRW_U] <;>
      try exact hasDerivAt_const t _
    · exact hi0i
    · exact hi0i
  · fin_cases mu <;> fin_cases nu <;> simp [gammaFLRW_U, dgammaFLRW_U] <;>
      try exact hasDerivAt_const t _
    · exact hi0i
    · exact hi0i

private lemma flrw_U_ricci_components {a a' a'' : ℝ} (ha : a ≠ 0) :
    let gam := gammaFLRW_U a a'
    let dgam := dgammaFLRW_U a a' a''
    let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
    let Rscal := ricciScalarFLRW4 (gFLRW_UInv a) Rmat
    let Gtf : Matrix (Fin 4) (Fin 4) ℝ := G_tf (gFLRW_U a) Rmat Rscal
    Rmat 0 0 = -3 * (a'' / a + 3 * (a' / a) ^ 2) ∧
    (Rmat 1 1 = a ^ 8 * (a'' / a + 5 * (a' / a) ^ 2) ∧
     Rmat 2 2 = a ^ 8 * (a'' / a + 5 * (a' / a) ^ 2) ∧
     Rmat 3 3 = a ^ 8 * (a'' / a + 5 * (a' / a) ^ 2)) ∧
    (∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0) ∧
    Rscal = 6 * a ^ 6 * (a'' / a + 4 * (a' / a) ^ 2) ∧
    Gtf 0 0 = -(3 / 2 : ℝ) * (a'' / a + 2 * (a' / a) ^ 2) ∧
    (Gtf 1 1 = -(a ^ 8 / 2) * (a'' / a + 2 * (a' / a) ^ 2) ∧
     Gtf 2 2 = -(a ^ 8 / 2) * (a'' / a + 2 * (a' / a) ^ 2) ∧
     Gtf 3 3 = -(a ^ 8 / 2) * (a'' / a + 2 * (a' / a) ^ 2)) ∧
    (∀ mu nu : Fin 4, mu ≠ nu → Gtf mu nu = 0) := by
  intro gam dgam Rmat Rscal Gtf
  have hR00 : Rmat 0 0 = -3 * (a'' / a + 3 * (a' / a) ^ 2) := by
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW_U, dgammaFLRW_U]
    simp; field_simp [ha]; ring
  have hR11 : Rmat 1 1 = a ^ 8 * (a'' / a + 5 * (a' / a) ^ 2) := by
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW_U, dgammaFLRW_U]
    simp; field_simp [ha]; ring
  have hR22 : Rmat 2 2 = a ^ 8 * (a'' / a + 5 * (a' / a) ^ 2) := by
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW_U, dgammaFLRW_U]
    simp; field_simp [ha]; ring
  have hR33 : Rmat 3 3 = a ^ 8 * (a'' / a + 5 * (a' / a) ^ 2) := by
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW_U, dgammaFLRW_U]
    simp; field_simp [ha]; ring
  have hRoff : ∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0 := by
    intro mu nu hne
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW_U, dgammaFLRW_U]
    fin_cases mu <;> fin_cases nu <;>
      first | exact absurd rfl hne | simp
  have hRscal : Rscal = 6 * a ^ 6 * (a'' / a + 4 * (a' / a) ^ 2) := by
    dsimp only [Rscal, ricciScalarFLRW4]
    simp only [Fin.sum_univ_four, gFLRW_UInv, Matrix.diagonal_apply]
    simp [hR00, hR11, hR22, hR33]
    field_simp [ha]; ring
  have hG00 : Gtf 0 0 = -(3 / 2 : ℝ) * (a'' / a + 2 * (a' / a) ^ 2) := by
    dsimp only [Gtf, G_tf]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hR00, hRscal, gFLRW_U,
      Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hG11 : Gtf 1 1 = -(a ^ 8 / 2) * (a'' / a + 2 * (a' / a) ^ 2) := by
    dsimp only [Gtf, G_tf]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hR11, hRscal, gFLRW_U,
      Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hG22 : Gtf 2 2 = -(a ^ 8 / 2) * (a'' / a + 2 * (a' / a) ^ 2) := by
    dsimp only [Gtf, G_tf]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hR22, hRscal, gFLRW_U,
      Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hG33 : Gtf 3 3 = -(a ^ 8 / 2) * (a'' / a + 2 * (a' / a) ^ 2) := by
    dsimp only [Gtf, G_tf]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hR33, hRscal, gFLRW_U,
      Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hGoff : ∀ mu nu : Fin 4, mu ≠ nu → Gtf mu nu = 0 := by
    intro mu nu hne
    dsimp only [Gtf, G_tf]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hRoff mu nu hne, zero_sub]
    have hg0 : gFLRW_U a mu nu = 0 := by
      unfold gFLRW_U; simp [hne]
    rw [hg0]; ring
  exact ⟨hR00, ⟨hR11, hR22, hR33⟩, hRoff, hRscal, hG00, ⟨hG11, hG22, hG33⟩, hGoff⟩

/-- Shifting `T -> T - rho_vac * g` shifts the `4D` contraction trace by `-4 * rho_vac`. -/
theorem tensorTrace4_vac_shift (g gInv T : Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : gInvᵀ = gInv) (hinv : gInv * g = 1) (rho_vac : ℝ) :
    tensorTrace4 gInv (T - rho_vac • g) = tensorTrace4 gInv T - 4 * rho_vac := by
  have htr : ∑ mu : Fin 4, ∑ nu : Fin 4, gInv mu nu * g mu nu = 4 := by
    rw [Finset.sum_comm]
    have hcol : ∀ nu : Fin 4, ∑ mu : Fin 4, gInv mu nu * g mu nu = 1 := by
      intro nu
      have h1 := congrFun (congrFun hinv nu) nu
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have hsym_col : ∀ mu : Fin 4, gInv mu nu = gInv nu mu := fun mu => by
        simpa [Matrix.transpose_apply] using (congrFun (congrFun hsym mu) nu).symm
      calc ∑ mu : Fin 4, gInv mu nu * g mu nu
          = ∑ mu : Fin 4, gInv nu mu * g mu nu :=
            Finset.sum_congr rfl fun mu _ => by rw [hsym_col mu]
        _ = 1 := h1
    simp_rw [hcol]
    norm_num
  unfold tensorTrace4
  simp_rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    ← mul_assoc, mul_comm _ rho_vac, mul_assoc, ← Finset.mul_sum]
  rw [htr]

/-- Strict vacuum-energy invariance of `T_tf` (`0` exact residual for ALL `rho_vac : R`). -/
theorem T_tf_vac_invariant (g T : Matrix (Fin 4) (Fin 4) ℝ) (Ttr rho_vac : ℝ) :
    T_tf g (T - rho_vac • g) (Ttr - 4 * rho_vac) = T_tf g T Ttr := by
  ext mu nu
  simp only [T_tf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Trace-free `4 x 4` FLRW Einstein equivalence on `DiscreteCosmology.gFLRW4`:
`G_tf = 8 pi G T_tf` iff `a''/a - (a'/a)^2 = -4 pi G (rho + P)`, strictly invariant under
`(rho, P) -> (rho + rho_vac, P - rho_vac)`. -/
theorem traceFree_FLRW4_iff (G a a' a'' rho P : ℝ) (ha : a ≠ 0) :
    let gam := gammaFLRW4 a a'
    let dgam := dgammaFLRW4 a a' a''
    let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
    let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
    (G_tf (gFLRW4 a) Rmat Rscal =
      (8 * Real.pi * G) • T_tf (gFLRW4 a) (T_FLRW4 a rho P)
        (tensorTrace4 (gFLRW4Inv a) (T_FLRW4 a rho P)) ↔
      a'' / a - (a' / a) ^ 2 = -4 * Real.pi * G * (rho + P)) ∧
    (∀ rho_vac : ℝ,
      T_FLRW4 a (rho + rho_vac) (P - rho_vac) = T_FLRW4 a rho P - rho_vac • gFLRW4 a ∧
      tensorTrace4 (gFLRW4Inv a) (T_FLRW4 a rho P) = -rho + 3 * P) := by
  intro gam dgam Rmat Rscal
  let fa : ℝ → ℝ := fun s => a + a' * s + (a'' / 2) * s ^ 2
  let fa' : ℝ → ℝ := fun s => a' + a'' * s
  let fa'' : ℝ → ℝ := fun _ => a''
  have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
  have hfa : HasDerivAt fa (fa' 0) 0 := by
    have h1 := ((hasDerivAt_const 0 a).fun_add (hid.const_mul a')).fun_add
      ((hid.fun_pow 2).const_mul (a'' / 2))
    refine h1.congr_deriv ?_
    simp [fa']
  have hfa' : HasDerivAt fa' (fa'' 0) 0 := by
    have h1 := (hasDerivAt_const 0 a').fun_add (hid.const_mul a'')
    refine h1.congr_deriv ?_
    simp [fa'']
  have hfa0 : fa 0 = a := by simp [fa]
  have hfa'0 : fa' 0 = a' := by simp [fa']
  have hfa''0 : fa'' 0 = a'' := rfl
  have hcomp := (DiscreteCosmology.Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.2.1
    fa fa' fa'' 0 (by simpa [hfa0] using ha) hfa hfa').2.2.2
  dsimp only at hcomp
  rw [hfa0, hfa'0, hfa''0] at hcomp
  rcases hcomp with ⟨hR00, ⟨hR11, hR22, hR33⟩, hRoff, hRscal, _⟩
  change Rmat 0 0 = -3 * a'' / a at hR00
  change Rmat 1 1 = a * a'' + 2 * a' ^ 2 at hR11
  change Rmat 2 2 = a * a'' + 2 * a' ^ 2 at hR22
  change Rmat 3 3 = a * a'' + 2 * a' ^ 2 at hR33
  change ∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0 at hRoff
  change Rscal = 6 * (a'' / a + (a' / a) ^ 2) at hRscal
  have hTtr : tensorTrace4 (gFLRW4Inv a) (T_FLRW4 a rho P) = -rho + 3 * P := by
    unfold tensorTrace4
    simp only [Fin.sum_univ_four, gFLRW4Inv, T_FLRW4, Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hGtf00 : G_tf (gFLRW4 a) Rmat Rscal 0 0 = -(3 / 2 : ℝ) * (a'' / a - (a' / a) ^ 2) := by
    simp only [G_tf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hR00, hRscal, gFLRW4,
      Matrix.diagonal_apply]
    simp; ring
  have hGtf_ii : ∀ i : Fin 4, i ≠ 0 →
      G_tf (gFLRW4 a) Rmat Rscal i i = -(a ^ 2 / 2) * (a'' / a - (a' / a) ^ 2) := by
    intro i hi
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · simp only [G_tf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hR11, hRscal, gFLRW4,
        Matrix.diagonal_apply]
      simp; field_simp [ha]; ring
    · simp only [G_tf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hR22, hRscal, gFLRW4,
        Matrix.diagonal_apply]
      simp; field_simp [ha]; ring
    · simp only [G_tf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hR33, hRscal, gFLRW4,
        Matrix.diagonal_apply]
      simp; field_simp [ha]; ring
  have hTtf00 : ((8 * Real.pi * G) • T_tf (gFLRW4 a) (T_FLRW4 a rho P) (-rho + 3 * P)) 0 0 =
      6 * Real.pi * G * (rho + P) := by
    simp only [Matrix.smul_apply, smul_eq_mul, T_tf, Matrix.sub_apply, T_FLRW4, gFLRW4,
      Matrix.diagonal_apply]
    simp; ring
  have hTtf_ii : ∀ i : Fin 4, i ≠ 0 →
      ((8 * Real.pi * G) • T_tf (gFLRW4 a) (T_FLRW4 a rho P) (-rho + 3 * P)) i i =
        2 * Real.pi * G * a ^ 2 * (rho + P) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp only [Matrix.smul_apply, smul_eq_mul, T_tf, Matrix.sub_apply, T_FLRW4, gFLRW4,
        Matrix.diagonal_apply]
      simp; ring
    · simp only [Matrix.smul_apply, smul_eq_mul, T_tf, Matrix.sub_apply, T_FLRW4, gFLRW4,
        Matrix.diagonal_apply]
      simp; ring
    · simp only [Matrix.smul_apply, smul_eq_mul, T_tf, Matrix.sub_apply, T_FLRW4, gFLRW4,
        Matrix.diagonal_apply]
      simp; ring
  constructor
  · rw [hTtr]
    constructor
    · intro hmat
      have h00 := congrFun (congrFun hmat 0) 0
      rw [hGtf00, hTtf00] at h00
      linarith
    · intro hdot
      ext mu nu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases nu with rfl | rfl | rfl | rfl
      · rw [hGtf00, hTtf00, hdot]; ring
      · simp [G_tf, T_tf, hRoff 0 1 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 0 2 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 0 3 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 1 0 (by decide), gFLRW4, T_FLRW4]
      · rw [hGtf_ii 1 (by decide), hTtf_ii 1 (by decide), hdot]; ring
      · simp [G_tf, T_tf, hRoff 1 2 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 1 3 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 2 0 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 2 1 (by decide), gFLRW4, T_FLRW4]
      · rw [hGtf_ii 2 (by decide), hTtf_ii 2 (by decide), hdot]; ring
      · simp [G_tf, T_tf, hRoff 2 3 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 3 0 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 3 1 (by decide), gFLRW4, T_FLRW4]
      · simp [G_tf, T_tf, hRoff 3 2 (by decide), gFLRW4, T_FLRW4]
      · rw [hGtf_ii 3 (by decide), hTtf_ii 3 (by decide), hdot]; ring
  · intro rho_vac
    refine ⟨?_, hTtr⟩
    ext mu nu
    fin_cases mu <;> fin_cases nu <;> simp [T_FLRW4, gFLRW4] <;> ring

/-- **Contracted Bianchi Integration Constant `Lambda_int` (`W3-3`, `CRY-134`):**
On flat FLRW `(a, a', a'', rho, P)`, the trace-free Einstein equation `a''/a - (a'/a)^2 = -4 pi G (rho + P)`
together with covariant fluid continuity `(rho a^3)' = -P (a^3)'` implies
`(3 (a'/a)^2 - 8 pi G rho)' = 0`, yielding a constant `Lambda_int : R` across all `t : R`.
Shifting `(rho, P) -> (rho + rho_vac, P - rho_vac)` preserves the trace-free equation, fluid
continuity, and `H(t) = a'(t)/a(t)` identically while shifting `Lambda_int -> Lambda_int - 8 pi G rho_vac`
(leaving `Lambda_int` unfixed!). -/
theorem bianchi_lambda_int_constant (G : ℝ) (a a' a'' rho rho' P : ℝ → ℝ)
    (ha0 : ∀ t : ℝ, a t ≠ 0)
    (ha : ∀ t : ℝ, HasDerivAt a (a' t) t)
    (ha' : ∀ t : ℝ, HasDerivAt a' (a'' t) t)
    (hrho : ∀ t : ℝ, HasDerivAt rho (rho' t) t)
    (htf : ∀ t : ℝ, a'' t / a t - (a' t / a t) ^ 2 = -4 * Real.pi * G * (rho t + P t))
    (hcont : ∀ t : ℝ, HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t) :
    (∀ t : ℝ, HasDerivAt (fun s => 3 * (a' s / a s) ^ 2 - 8 * Real.pi * G * rho s) 0 t) ∧
    (∃ Lambda_int : ℝ, ∀ t : ℝ, 3 * (a' t / a t) ^ 2 - 8 * Real.pi * G * rho t = Lambda_int) ∧
    (∀ rho_vac : ℝ,
      (∀ t : ℝ, a'' t / a t - (a' t / a t) ^ 2 =
        -4 * Real.pi * G * ((rho t + rho_vac) + (P t - rho_vac))) ∧
      (∀ t : ℝ, HasDerivAt (fun s => (rho s + rho_vac) * a s ^ 3)
        (-(P t - rho_vac) * (3 * a t ^ 2 * a' t)) t) ∧
      (∀ Lambda_int : ℝ,
        (∀ t : ℝ, 3 * (a' t / a t) ^ 2 - 8 * Real.pi * G * rho t = Lambda_int) →
        ∀ t : ℝ, 3 * (a' t / a t) ^ 2 - 8 * Real.pi * G * (rho t + rho_vac) =
          Lambda_int - 8 * Real.pi * G * rho_vac)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => 3 * (a' s / a s) ^ 2 - 8 * Real.pi * G * rho s) 0 t := by
    intro t
    have hprod : HasDerivAt (fun s => rho s * a s ^ 3)
        (rho' t * a t ^ 3 + rho t * (3 * a t ^ 2 * a' t)) t := by
      refine ((hrho t).fun_mul ((ha t).fun_pow 3)).congr_deriv ?_
      ring
    have huniq := hprod.unique (hcont t)
    have ha3 : a t ^ 3 ≠ 0 := pow_ne_zero 3 (ha0 t)
    have hrho_eq : rho' t = -3 * (a' t / a t) * (rho t + P t) := by
      have hm : a t ^ 3 * (rho' t + 3 * (a' t / a t) * (rho t + P t)) = 0 := by
        calc a t ^ 3 * (rho' t + 3 * (a' t / a t) * (rho t + P t))
            = rho' t * a t ^ 3 + rho t * (3 * a t ^ 2 * a' t) - (-P t * (3 * a t ^ 2 * a' t)) := by
              field_simp [ha0 t]; ring
          _ = 0 := sub_eq_zero.mpr huniq
      have hz := (mul_eq_zero.mp hm).resolve_left ha3
      linarith
    have hH : HasDerivAt (fun s => a' s / a s) ((a'' t * a t - a' t ^ 2) / a t ^ 2) t :=
      ((ha' t).fun_div (ha t) (ha0 t)).congr_deriv (by ring)
    have hH2 : HasDerivAt (fun s => 3 * (a' s / a s) ^ 2)
        (6 * (a' t / a t) * ((a'' t * a t - a' t ^ 2) / a t ^ 2)) t := by
      refine ((hH.fun_pow 2).const_mul 3).congr_deriv ?_; ring
    have hR : HasDerivAt (fun s => 8 * Real.pi * G * rho s) (8 * Real.pi * G * rho' t) t :=
      (hrho t).const_mul (8 * Real.pi * G)
    refine (hH2.fun_sub hR).congr_deriv ?_
    have hsplit : (a'' t * a t - a' t ^ 2) / a t ^ 2 = a'' t / a t - (a' t / a t) ^ 2 := by
      field_simp [ha0 t]
    rw [hsplit, htf t, hrho_eq]
    ring
  have hconst : ∃ Lambda_int : ℝ, ∀ t : ℝ,
      3 * (a' t / a t) ^ 2 - 8 * Real.pi * G * rho t = Lambda_int := by
    refine ⟨3 * (a' 0 / a 0) ^ 2 - 8 * Real.pi * G * rho 0, fun t => ?_⟩
    exact eq_const_of_hasDerivAt_zero _ hderiv t 0
  refine ⟨hderiv, hconst, fun rho_vac => ⟨?_, ?_, ?_⟩⟩
  · intro t; rw [htf t]; ring
  · intro t
    have hfun : (fun s => (rho s + rho_vac) * a s ^ 3) =
        fun s => rho s * a s ^ 3 + rho_vac * a s ^ 3 := by
      ext s; ring
    rw [hfun]
    have ha3_d : HasDerivAt (fun s => rho_vac * a s ^ 3) (rho_vac * (3 * a t ^ 2 * a' t)) t := by
      refine (((ha t).fun_pow 3).const_mul rho_vac).congr_deriv ?_; ring
    refine ((hcont t).fun_add ha3_d).congr_deriv ?_; ring
  · intro Lambda_int hL t
    have ht := hL t
    linarith

/-- Spatial mean over all `864` sites of `FCC12`. -/
noncomputable def meanFCC (ρ : FCC12 → ℝ) : ℝ :=
  (∑ x : FCC12, ρ x) / 864

/-- `FCC12` zero-mean decoupling: `lapFCC` annihilates constants, `meanFCC` absorbs uniform shifts
`rho -> rho + c`, and `rho - meanFCC rho` has zero sum and cancels `c` identically. -/
theorem fcc12_zero_mean_decoupling :
    Fintype.card FCC12 = 864 ∧
    (∀ φ : FCC12 → ℝ, ∑ x : FCC12, lapFCC φ x = 0) ∧
    (∀ (φ : FCC12 → ℝ) (c : ℝ), lapFCC (fun x => φ x + c) = lapFCC φ) ∧
    (∀ (ρ : FCC12 → ℝ) (c : ℝ), meanFCC (fun x => ρ x + c) = meanFCC ρ + c) ∧
    (∀ ρ : FCC12 → ℝ, ∑ x : FCC12, (ρ x - meanFCC ρ) = 0) ∧
    (∀ (ρ : FCC12 → ℝ) (c : ℝ) (x : FCC12),
      (ρ x + c) - meanFCC (fun y => ρ y + c) = ρ x - meanFCC ρ) := by
  have hcard : Fintype.card FCC12 = 864 :=
    DiscreteCosmology.Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.1.1
  have hzero : ∀ φ : FCC12 → ℝ, ∑ x : FCC12, lapFCC φ x = 0 :=
    DiscreteCosmology.Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.1.2
  have hsum_const : ∀ c : ℝ, ∑ _x : FCC12, c = 864 * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  have hlap_c : ∀ (φ : FCC12 → ℝ) (c : ℝ), lapFCC (fun x => φ x + c) = lapFCC φ := by
    intro φ c
    ext x
    unfold lapFCC divFCC d0FCC
    simp only [add_sub_add_right_eq_sub]
  have hmean_c : ∀ (ρ : FCC12 → ℝ) (c : ℝ), meanFCC (fun x => ρ x + c) = meanFCC ρ + c := by
    intro ρ c
    unfold meanFCC
    rw [Finset.sum_add_distrib, hsum_const]
    ring
  have hzm_sum : ∀ ρ : FCC12 → ℝ, ∑ x : FCC12, (ρ x - meanFCC ρ) = 0 := by
    intro ρ
    rw [Finset.sum_sub_distrib, hsum_const]
    unfold meanFCC
    ring
  refine ⟨hcard, hzero, hlap_c, hmean_c, hzm_sum, fun ρ c x => ?_⟩
  rw [hmean_c]
  ring

/-- Index embedding of `A_9 = SL(10)` inside `E_{10}` (deleting node `1`, 1-based `alpha_2`). -/
def idxA9 : Fin 9 → Fin 10 := ![0, 2, 3, 4, 5, 6, 7, 8, 9]

/-- Exact `9 x 9` submatrix of `cartanE 10` on `idxA9`. -/
def cartanA9 : Matrix (Fin 9) (Fin 9) ℤ :=
  (cartanE 10).submatrix idxA9 idxA9

private lemma cartanA9_check :
    cartanA9 = Matrix.of (fun i j : Fin 9 =>
      if i = j then (2 : ℤ) else if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0) := by
  decide +kernel

private lemma threePhiDW_col_sums :
    (∀ k : Fin 10, k ≠ 1 → ∑ i : Fin 10, (threePhiDW *ᵥ eVec 10 k) i = 0) ∧
    (∑ i : Fin 10, (threePhiDW *ᵥ eVec 10 1) i = -1) := by
  decide +kernel

/-- **`E_{10}` `A_9 = SL(10)` Tracelessness vs `alpha_2` Volume Shift:**
Deleting node `1` (`alpha_2`) leaves the exact `9 x 9` `A_9` Cartan matrix whose `9` simple roots
are strictly volume-preserving (`sum = 0` under `PhiDW_Q`), while ONLY `k = 1` shifts volume (`sum = -1/3`). -/
theorem E10_A9_SL10_traceless_vs_alpha2_volume :
    cartanA9 = Matrix.of (fun i j : Fin 9 =>
      if i = j then (2 : ℤ) else if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0) ∧
    (∀ k : Fin 10, k ≠ 1 →
      ∑ i : Fin 10, (PhiDW_Q *ᵥ (fun l => (eVec 10 k l : ℚ))) i = 0) ∧
    ∑ i : Fin 10, (PhiDW_Q *ᵥ (fun l => (eVec 10 1 l : ℚ))) i = -(1 / 3 : ℚ) := by
  have hscale : ∀ (k : Fin 10),
      (∑ i : Fin 10, (PhiDW_Q *ᵥ (fun l => (eVec 10 k l : ℚ))) i) =
        (1 / 3 : ℚ) * ((∑ i : Fin 10, (threePhiDW *ᵥ eVec 10 k) i : ℤ) : ℚ) := by
    intro k
    unfold PhiDW_Q
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Int.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct]
  refine ⟨cartanA9_check, fun k hk => ?_, ?_⟩
  · rw [hscale k, threePhiDW_col_sums.1 k hk, Int.cast_zero, mul_zero]
  · rw [hscale 1, threePhiDW_col_sums.2]
    norm_num

/-- **Section 1 Theorem (`UnimodularFLRW_BianchiLambdaInt_FCC12ZeroMean_And_E10SL10Traceless`):**
Exact UV vacuum-energy decoupling in `4 x 4` unimodular FLRW (`g_U`, `G_tf`, `T_tf`, Bianchi `Lambda_int`),
`864`-site `FCC12` zero-mean decoupling, and `E_{10}` `SL(10)` tracelessness vs `alpha_2`. -/
theorem UnimodularFLRW_BianchiLambdaInt_FCC12ZeroMean_And_E10SL10Traceless :
    (∀ a : ℝ, a ≠ 0 → (gFLRW_U a).det = -1 ∧ gFLRW_U a * gFLRW_UInv a = 1) ∧
    (∀ (a a' a'' : ℝ → ℝ) (t : ℝ), a t ≠ 0 → HasDerivAt a (a' t) t → HasDerivAt a' (a'' t) t →
      (∀ mu nu : Fin 4, HasDerivAt (fun s => gFLRW_U (a s) mu nu) (dgFLRW_U (a t) (a' t) 0 mu nu) t) ∧
      (∀ lam mu nu : Fin 4,
        koszulFLRW4 (gFLRW_UInv (a t)) (dgFLRW_U (a t) (a' t)) lam mu nu =
          gammaFLRW_U (a t) (a' t) lam mu nu ∧
        HasDerivAt (fun s => gammaFLRW_U (a s) (a' s) lam mu nu)
          (dgammaFLRW_U (a t) (a' t) (a'' t) 0 lam mu nu) t) ∧
      (let Rmat := Matrix.of (ricciTensorFLRW4 (gammaFLRW_U (a t) (a' t)) (dgammaFLRW_U (a t) (a' t) (a'' t)))
       let Rscal := ricciScalarFLRW4 (gFLRW_UInv (a t)) Rmat
       let Gtf := G_tf (gFLRW_U (a t)) Rmat Rscal
       Rscal = 6 * a t ^ 6 * (a'' t / a t + 4 * (a' t / a t) ^ 2) ∧
       Gtf 0 0 = -(3 / 2 : ℝ) * (a'' t / a t + 2 * (a' t / a t) ^ 2) ∧
       (Gtf 1 1 = -(a t ^ 8 / 2) * (a'' t / a t + 2 * (a' t / a t) ^ 2) ∧
        Gtf 2 2 = -(a t ^ 8 / 2) * (a'' t / a t + 2 * (a' t / a t) ^ 2) ∧
        Gtf 3 3 = -(a t ^ 8 / 2) * (a'' t / a t + 2 * (a' t / a t) ^ 2)) ∧
       ∀ mu nu : Fin 4, mu ≠ nu → Gtf mu nu = 0)) ∧
    (∀ (g gInv T : Matrix (Fin 4) (Fin 4) ℝ) (Ttr rho_vac : ℝ),
      (gInvᵀ = gInv → gInv * g = 1 →
        tensorTrace4 gInv (T - rho_vac • g) = tensorTrace4 gInv T - 4 * rho_vac) ∧
      T_tf g (T - rho_vac • g) (Ttr - 4 * rho_vac) = T_tf g T Ttr) ∧
    (∀ (G a a' a'' rho P : ℝ), a ≠ 0 →
      let Rmat := Matrix.of (ricciTensorFLRW4 (gammaFLRW4 a a') (dgammaFLRW4 a a' a''))
      let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
      G_tf (gFLRW4 a) Rmat Rscal =
        (8 * Real.pi * G) • T_tf (gFLRW4 a) (T_FLRW4 a rho P)
          (tensorTrace4 (gFLRW4Inv a) (T_FLRW4 a rho P)) ↔
        a'' / a - (a' / a) ^ 2 = -4 * Real.pi * G * (rho + P)) ∧
    (∀ (G : ℝ) (a a' a'' rho rho' P : ℝ → ℝ),
      (∀ t, a t ≠ 0) → (∀ t, HasDerivAt a (a' t) t) → (∀ t, HasDerivAt a' (a'' t) t) →
      (∀ t, HasDerivAt rho (rho' t) t) →
      (∀ t, a'' t / a t - (a' t / a t) ^ 2 = -4 * Real.pi * G * (rho t + P t)) →
      (∀ t, HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t) →
      (∀ t, HasDerivAt (fun s => 3 * (a' s / a s) ^ 2 - 8 * Real.pi * G * rho s) 0 t) ∧
      (∃ Lambda_int : ℝ, ∀ t, 3 * (a' t / a t) ^ 2 - 8 * Real.pi * G * rho t = Lambda_int) ∧
      (∀ rho_vac : ℝ, ∀ Lambda_int : ℝ,
        (∀ t, 3 * (a' t / a t) ^ 2 - 8 * Real.pi * G * rho t = Lambda_int) →
        ∀ t, 3 * (a' t / a t) ^ 2 - 8 * Real.pi * G * (rho t + rho_vac) =
          Lambda_int - 8 * Real.pi * G * rho_vac)) ∧
    (Fintype.card FCC12 = 864 ∧
      (∀ φ : FCC12 → ℝ, ∑ x : FCC12, lapFCC φ x = 0) ∧
      (∀ (φ : FCC12 → ℝ) (c : ℝ), lapFCC (fun x => φ x + c) = lapFCC φ) ∧
      (∀ (ρ : FCC12 → ℝ) (c : ℝ), meanFCC (fun x => ρ x + c) = meanFCC ρ + c) ∧
      (∀ ρ : FCC12 → ℝ, ∑ x : FCC12, (ρ x - meanFCC ρ) = 0) ∧
      (∀ (ρ : FCC12 → ℝ) (c : ℝ) (x : FCC12),
        (ρ x + c) - meanFCC (fun y => ρ y + c) = ρ x - meanFCC ρ)) ∧
    (cartanA9 = Matrix.of (fun i j : Fin 9 =>
      if i = j then (2 : ℤ) else if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1 else 0) ∧
     (∀ k : Fin 10, k ≠ 1 →
      ∑ i : Fin 10, (PhiDW_Q *ᵥ (fun l => (eVec 10 k l : ℚ))) i = 0) ∧
     ∑ i : Fin 10, (PhiDW_Q *ᵥ (fun l => (eVec 10 1 l : ℚ))) i = -(1 / 3 : ℚ)) := by
  refine ⟨gFLRW_U_det_and_inv, ?_, ?_, ?_, ?_, fcc12_zero_mean_decoupling,
    E10_A9_SL10_traceless_vs_alpha2_volume⟩
  · intro a a' a'' t ha0 ha ha'
    refine ⟨fun mu nu => gFLRW_U_hasDerivAt_t ha0 ha mu nu,
      fun lam mu nu => ⟨koszulFLRW_U_eq_gamma ha0 lam mu nu, gammaFLRW_U_hasDerivAt_t ha ha' ha0 lam mu nu⟩, ?_⟩
    obtain ⟨_, _, _, hRscal, hG00, hGii, hGoff⟩ := flrw_U_ricci_components (a := a t) (a' := a' t) (a'' := a'' t) ha0
    exact ⟨hRscal, hG00, hGii, hGoff⟩
  · intro g gInv T Ttr rho_vac
    exact ⟨fun hs hi => tensorTrace4_vac_shift g gInv T hs hi rho_vac,
      T_tf_vac_invariant g T Ttr rho_vac⟩
  · intro G a a' a'' rho P ha0
    exact (traceFree_FLRW4_iff G a a' a'' rho P ha0).1
  · intro G a a' a'' rho rho' P ha0 ha ha' hrho htf hcont
    obtain ⟨hd, hc, hshift⟩ := bianchi_lambda_int_constant G a a' a'' rho rho' P ha0 ha ha' hrho htf hcont
    exact ⟨hd, hc, fun rho_vac Lambda_int hL t => (hshift rho_vac).2.2 Lambda_int hL t⟩


/-! ## §2 Exact `E_8` / `E_{10}` `P_F` vs `D_8` Parity Equivalence & `L = 0, 1, 2, 3` Supertrace Dichotomy (`W3-3`, `CRY-134`) -/

/-- `P_F` even predicate (`r 5 % 2 = 0`, node 6). -/
def isPFBoson (r : Fin 8 → ℤ) : Bool := decide (r 5 % 2 = 0)

/-- `D_8` spinor parity even predicate (`r 0 % 2 = 0`, node 1). -/
def isD8Boson (r : Fin 8 → ℤ) : Bool := decide (r 0 % 2 = 0)

/-- Certified `D_8` even (`112`) and odd (`128`) subsets of `e8Roots`. -/
def d8BosonRoots : List (Fin 8 → ℤ) := e8Roots.filter isD8Boson
def d8FermionRoots : List (Fin 8 → ℤ) := e8Roots.filter (fun r => !isD8Boson r)

private lemma d8_pf_counts_check :
    d8BosonRoots.length = 112 ∧ d8FermionRoots.length = 128 ∧
    pfPlusRoots.length = 112 ∧ pfMinusRoots.length = 128 := by
  decide +kernel

private lemma d8Boson_wire_gram (a b : Fin 8) :
    ((d8BosonRoots.map toWire2).map fun u => u a * u b).sum = if a = b then 112 else 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private lemma d8Fermion_wire_gram (a b : Fin 8) :
    ((d8FermionRoots.map toWire2).map fun u => u a * u b).sum = if a = b then 128 else 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- Exact `E_8` `D_8` spinor-parity spherical 2-design matching `P_F` (`28 : 32 = 7 : 8`). -/
theorem d8_spherical_2design (v : Fin 8 → ℝ) :
    (d8BosonRoots.map fun r => (pair8R v r) ^ 2).sum = 28 * q8R v ∧
    (d8FermionRoots.map fun r => (pair8R v r) ^ 2).sum = 32 * q8R v := by
  have hgen : ∀ (L : List (Fin 8 → ℤ)) (c : ℤ),
      (∀ a b : Fin 8, ((L.map toWire2).map fun u => u a * u b).sum = if a = b then 4 * c else 0) →
      (L.map fun r => (pair8R v r) ^ 2).sum = (c : ℝ) * q8R v := by
    intro L c hmat
    have h16 := sum_pair8R_sq_via_wire L (L.map toWire2) List.Perm.rfl v
    have hrhs : ∑ a : Fin 8, ∑ b : Fin 8,
        ((((L.map toWire2).map fun u => u a * u b).sum : ℤ) : ℝ) * toWire2R v a * toWire2R v b =
        (4 * (c : ℝ)) * (4 * q8R v) := by
      rw [four_mul_q8R_eq_wire, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : ∀ b : Fin 8,
          ((((L.map toWire2).map fun u => u a * u b).sum : ℤ) : ℝ) * toWire2R v a * toWire2R v b =
            if b = a then 4 * (c : ℝ) * (toWire2R v a) ^ 2 else 0 := by
        intro b
        rw [hmat a b]
        by_cases hba : b = a
        · subst hba; simp; ring
        · have hab : a ≠ b := Ne.symm hba
          simp [hab, hba]
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hrhs] at h16
    linarith
  exact ⟨by simpa using hgen d8BosonRoots 28 d8Boson_wire_gram,
    by simpa using hgen d8FermionRoots 32 d8Fermion_wire_gram⟩

/-- Explicit `17`-step `W(E_8)` word conjugating `D_8` wire character `2 e_0 = (0, 1, -1, 0, 0, 0, 0, 0)`
onto `-kMatter = -(0, 1, 0, 0, 1, 0, 0, 0)`. -/
def wD8toPFSteps : List (Fin 8) :=
  [0, 1, 2, 3, 1, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5]

/-- Explicit `W(E_8)` lattice isometry `wD8toPF : Z^8 -> Z^8`. -/
def wD8toPF (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  wD8toPFSteps.foldl (fun u j => sE 8 j u) x

/-- Explicit inverse `W(E_8)` isometry `wPFtoD8 : Z^8 -> Z^8`. -/
def wPFtoD8 (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  wD8toPFSteps.reverse.foldl (fun u j => sE 8 j u) x

private lemma wD8toPF_key_check :
    wD8toPF ![0, 1, -1, 0, 0, 0, 0, 0] = ![0, -1, 0, 0, -1, 0, 0, 0] := by
  decide +kernel

private lemma sE_foldl_reverse (steps : List (Fin 8)) (x : Fin 8 → ℤ) :
    steps.reverse.foldl (fun u j => sE 8 j u) (steps.foldl (fun u j => sE 8 j u) x) = x := by
  induction steps generalizing x with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (sE 8 k x), sE_invol 8 k x]

private lemma sE_foldl_preserves_pair (steps : List (Fin 8)) (x y : Fin 8 → ℤ) :
    pairE 8 (steps.foldl (fun u j => sE 8 j u) x) (steps.foldl (fun u j => sE 8 j u) y) =
      pairE 8 x y := by
  induction steps generalizing x y with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.foldl_cons]
      rw [ih, ThreeGenerations.sE_preserves_pairE 8 k x y]

private lemma pairE8_eq_pair8 (x y : Fin 8 → ℤ) : pairE 8 x y = pair8 x y := by
  have h : cartanE 8 = E8lit := by decide +kernel
  simp [pairE, pair8, h]

/-- **All-Orders `P_F` vs `D_8` Equivalence on `Z^8` (`W3-3`):**
`wD8toPF` and `wPFtoD8` form an explicit `E_8`-isometry bijection `Z^8 <-> Z^8` preserving `pair8`
(and every norm shell `nrm8 x = 2 h`) while mapping `D_8` parity `x 0 % 2` identically to `P_F`
parity `(wD8toPF x) 5 % 2` for ALL `x : Fin 8 -> Z`. -/
theorem wD8toPF_all_orders_equiv (x y : Fin 8 → ℤ) :
    wPFtoD8 (wD8toPF x) = x ∧
    wD8toPF (wPFtoD8 x) = x ∧
    pair8 (wD8toPF x) (wD8toPF y) = pair8 x y ∧
    (wD8toPF x) 5 % 2 = x 0 % 2 := by
  have h1 : wPFtoD8 (wD8toPF x) = x := sE_foldl_reverse wD8toPFSteps x
  have h2 : wD8toPF (wPFtoD8 x) = x := by
    unfold wD8toPF wPFtoD8
    have hrev : wD8toPFSteps.reverse.reverse = wD8toPFSteps := List.reverse_reverse _
    conv_lhs => rhs; rw [← hrev]
    simpa [List.reverse_reverse] using sE_foldl_reverse wD8toPFSteps.reverse x
  have hpair : pair8 (wD8toPF x) (wD8toPF y) = pair8 x y := by
    rw [← pairE8_eq_pair8, ← pairE8_eq_pair8]
    exact sE_foldl_preserves_pair wD8toPFSteps x y
  have hpar : (wD8toPF x) 5 % 2 = x 0 % 2 := by
    have hkey := sE_foldl_preserves_pair wD8toPFSteps x ![0, 1, -1, 0, 0, 0, 0, 0]
    change pairE 8 (wD8toPF x) (wD8toPF ![0, 1, -1, 0, 0, 0, 0, 0]) =
      pairE 8 x ![0, 1, -1, 0, 0, 0, 0, 0] at hkey
    rw [wD8toPF_key_check, pairE8_eq_pair8, pairE8_eq_pair8] at hkey
    have hL : pair8 (wD8toPF x) ![0, -1, 0, 0, -1, 0, 0, 0] =
        -2 * ((wD8toPF x) 1 - (wD8toPF x) 3 + (wD8toPF x) 4) + (wD8toPF x) 5 := by
      simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    have hR : pair8 x ![0, 1, -1, 0, 0, 0, 0, 0] = x 0 + 2 * x 1 - 2 * x 2 := by
      simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
    rw [hL, hR] at hkey
    omega
  exact ⟨h1, h2, hpair, hpar⟩

/-- Exact nonnegativity `0 <= pair8 x x` on all of `Z^8` from `4 * pair8 x x = sum (toWire2 x k)^2`. -/
theorem four_mul_pair8_eq_wire_sq (x : Fin 8 → ℤ) :
    4 * pair8 x x = ∑ k : Fin 8, (toWire2 x k) ^ 2 ∧ 0 ≤ pair8 x x := by
  have heq : 4 * pair8 x x = ∑ k : Fin 8, (toWire2 x k) ^ 2 := by
    simp [pair8, toWire2, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  have hnn : 0 ≤ 4 * pair8 x x := by
    rw [heq]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  exact ⟨heq, by omega⟩

/-! ### §2B Truncated Integer `q`-Series Engine (`phi`, `theta4`, `eta^{-8}`) & `E_8` Shell Verification -/

def coeffAt (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

def listAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

def listSub (a b : List ℤ) : List ℤ := listAdd a (b.map Neg.neg)

def listScale (c : ℤ) (b : List ℤ) : List ℤ := if c = 0 then [] else b.map (c * ·)

def listMulTrunc : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | _, [], _ => []
  | n + 1, c :: cs, b =>
    (listAdd ((listScale c b).take (n + 1)) (0 :: listMulTrunc n cs b)).take (n + 1)

def listSqTrunc (N : ℕ) (a : List ℤ) : List ℤ := listMulTrunc N a a

def listPow8Trunc (N : ℕ) (a : List ℤ) : List ℤ :=
  let a2 := listSqTrunc N a
  let a4 := listSqTrunc N a2
  listSqTrunc N a4

def listInvAux (aDrop1 : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, accRev => accRev.reverse
  | k + 1, accRev =>
    let nxt := -((List.zipWith (· * ·) aDrop1 accRev).sum)
    listInvAux aDrop1 k (nxt :: accRev)

def listInvTrunc (N : ℕ) (a : List ℤ) : List ℤ :=
  if N = 0 then [] else listInvAux (a.drop 1) (N - 1) [1]

def shiftLeft (k : ℕ) (a : List ℤ) : List ℤ := a.drop k

def dilateSeries (d N : ℕ) (a : List ℤ) : List ℤ :=
  (List.range N).map fun k => if k % d = 0 then coeffAt a (k / d) else 0

def unitSeries : List ℤ := [1]

def phiStep (m N : ℕ) (a : List ℤ) : List ℤ :=
  listSub (a.take N) ((List.replicate m 0 ++ a).take N)

def phiSeries (N : ℕ) : List ℤ :=
  (List.range (N - 1)).foldl (fun acc i => phiStep (i + 1) N acc) [1]

def oddProdSeries (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun acc m => if 2 * m + 1 < N then phiStep (2 * m + 1) N acc else acc) [1]

def theta4FromPhi (N : ℕ) : List ℤ :=
  let p := phiSeries N
  let p2 := dilateSeries 2 N p
  listMulTrunc N (listSqTrunc N p) (listInvTrunc N p2)

def theta4FromSum (N : ℕ) : List ℤ :=
  (List.range N).map fun k =>
    let r := Nat.sqrt k
    if r * r = k then (if k = 0 then 1 else if r % 2 = 0 then 2 else -2) else 0

def thetaPFSeries (N : ℕ) : List ℤ := listPow8Trunc N (theta4FromPhi N)

def etaInv8Series (N : ℕ) : List ℤ := listPow8Trunc N (listInvTrunc N (phiSeries N))

private lemma coeffAt_cons_zero (x : ℤ) (xs : List ℤ) : coeffAt (x :: xs) 0 = x := rfl

private lemma coeffAt_cons_succ (x : ℤ) (xs : List ℤ) (k : ℕ) :
    coeffAt (x :: xs) (k + 1) = coeffAt xs k := rfl

private lemma coeffAt_take (n : ℕ) (l : List ℤ) (k : ℕ) (hk : k < n) :
    coeffAt (l.take n) k = coeffAt l k := by
  induction n generalizing l k with
  | zero => omega
  | succ n ih =>
      cases l with
      | nil => simp [coeffAt]
      | cons x xs =>
          cases k with
          | zero => rfl
          | succ m =>
              simp only [List.take_succ_cons, coeffAt_cons_succ]
              exact ih xs m (by omega)

private lemma coeffAt_listAdd (a b : List ℤ) (k : ℕ) :
    coeffAt (listAdd a b) k = coeffAt a k + coeffAt b k := by
  induction a generalizing b k with
  | nil => simp [listAdd, coeffAt]
  | cons x xs ih =>
      cases b with
      | nil => simp [listAdd, coeffAt]
      | cons y ys =>
          cases k with
          | zero => rfl
          | succ m => exact ih ys m

private lemma coeffAt_listScale (c : ℤ) (b : List ℤ) (k : ℕ) :
    coeffAt (listScale c b) k = c * coeffAt b k := by
  by_cases hc : c = 0
  · subst hc; simp [listScale, coeffAt]
  · simp only [listScale, hc, ite_false]
    induction b generalizing k with
    | nil => simp [coeffAt]
    | cons y ys ih =>
        cases k with
        | zero => rfl
        | succ m => exact ih m

private lemma coeffAt_listMulTrunc :
    ∀ (N : ℕ) (a b : List ℤ) (k : ℕ), k < N →
      coeffAt (listMulTrunc N a b) k = ∑ j ∈ Finset.range (k + 1), coeffAt a j * coeffAt b (k - j)
  | 0, _, _, _, hk => by omega
  | _ + 1, [], b, k, _ => by simp [listMulTrunc, coeffAt]
  | n + 1, c :: cs, b, k, hk => by
      simp only [listMulTrunc]
      rw [coeffAt_take (n + 1) _ k hk, coeffAt_listAdd, coeffAt_take (n + 1) _ k hk, coeffAt_listScale]
      cases k with
      | zero =>
          simp [coeffAt]
      | succ m =>
          rw [coeffAt_cons_succ, coeffAt_listMulTrunc n cs b m (by omega)]
          conv_rhs => rw [Finset.sum_range_succ', Nat.sub_zero, coeffAt_cons_zero]
          have hshift : ∑ j ∈ Finset.range (m + 1), coeffAt cs j * coeffAt b (m - j) =
              ∑ j ∈ Finset.range (m + 1), coeffAt (c :: cs) (j + 1) * coeffAt b (m + 1 - (j + 1)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [coeffAt_cons_succ]
          rw [hshift]
          ring

private lemma coeffAt_listMulTrunc_poly {N : ℕ} {a b : List ℤ} {p q : Polynomial ℤ}
    (ha : ∀ k < N, coeffAt a k = p.coeff k) (hb : ∀ k < N, coeffAt b k = q.coeff k)
    {k : ℕ} (hk : k < N) :
    coeffAt (listMulTrunc N a b) k = (p * q).coeff k := by
  rw [coeffAt_listMulTrunc N a b k hk, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => p.coeff x * q.coeff y) k,
    Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < N := by rw [Finset.mem_range] at hj; omega
  have hkj_lt : k - j < N := by omega
  rw [ha j hj_lt, hb (k - j) hkj_lt]

/-! ### §2C Exact `E_8` `D_8 - S^+` Shell Counts Matching `theta_4(q)^8` Up to `q^6` -/

private def S_d8 : Finset ℤ := Finset.Icc (-4 : ℤ) 4
private def S_sp : Finset ℤ := (Finset.Icc (-7 : ℤ) 7).filter fun z => z % 2 ≠ 0

private noncomputable def t3Poly : Polynomial ℤ :=
  ∑ z ∈ S_d8, Polynomial.X ^ (z.natAbs ^ 2)

private noncomputable def t4Poly : Polynomial ℤ :=
  ∑ z ∈ S_d8, Polynomial.C ((-1 : ℤ) ^ z.natAbs) * Polynomial.X ^ (z.natAbs ^ 2)

private noncomputable def t2Poly : Polynomial ℤ :=
  ∑ z ∈ S_sp, Polynomial.X ^ (z.natAbs ^ 2)

private def t3List : List ℤ :=
  (List.range 49).map fun k => (S_d8.filter fun z => z.natAbs ^ 2 = k).card

private def t4List : List ℤ :=
  (List.range 49).map fun k => ∑ z ∈ S_d8.filter fun z => z.natAbs ^ 2 = k, (-1 : ℤ) ^ z.natAbs

private def t2List : List ℤ :=
  (List.range 49).map fun k => (S_sp.filter fun z => z.natAbs ^ 2 = k).card

private lemma coeffAt_t3List (k : ℕ) (hk : k < 49) : coeffAt t3List k = t3Poly.coeff k := by
  have hk_get : coeffAt t3List k = ((S_d8.filter fun z => z.natAbs ^ 2 = k).card : ℤ) := by
    unfold coeffAt t3List
    have hlen : k < ((List.range 49).map fun k => ((S_d8.filter fun z => z.natAbs ^ 2 = k).card : ℤ)).length := by
      simpa using hk
    rw [List.getD_eq_getElem _ _ hlen]
    simp [List.getElem_map]
  rw [hk_get, t3Poly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.natAbs ^ 2 = k
  · simp [hz]
  · simp [hz, Ne.symm hz]

private lemma coeffAt_t4List (k : ℕ) (hk : k < 49) : coeffAt t4List k = t4Poly.coeff k := by
  have hk_get : coeffAt t4List k = ∑ z ∈ S_d8.filter fun z => z.natAbs ^ 2 = k, (-1 : ℤ) ^ z.natAbs := by
    unfold coeffAt t4List
    have hlen : k < ((List.range 49).map fun k => ∑ z ∈ S_d8.filter fun z => z.natAbs ^ 2 = k, (-1 : ℤ) ^ z.natAbs).length := by
      simpa using hk
    rw [List.getD_eq_getElem _ _ hlen]
    simp [List.getElem_map]
  rw [hk_get, t4Poly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.natAbs ^ 2 = k
  · simp [hz]
  · simp [hz, Ne.symm hz]

private lemma coeffAt_t2List (k : ℕ) (hk : k < 49) : coeffAt t2List k = t2Poly.coeff k := by
  have hk_get : coeffAt t2List k = ((S_sp.filter fun z => z.natAbs ^ 2 = k).card : ℤ) := by
    unfold coeffAt t2List
    have hlen : k < ((List.range 49).map fun k => ((S_sp.filter fun z => z.natAbs ^ 2 = k).card : ℤ)).length := by
      simpa using hk
    rw [List.getD_eq_getElem _ _ hlen]
    simp [List.getElem_map]
  rw [hk_get, t2Poly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.natAbs ^ 2 = k
  · simp [hz]
  · simp [hz, Ne.symm hz]

private lemma listPow8_eq_poly8 {a : List ℤ} {p : Polynomial ℤ} {N : ℕ}
    (ha : ∀ k < N, coeffAt a k = p.coeff k) :
    ∀ k < N, coeffAt (listPow8Trunc N a) k = (p ^ 8).coeff k := by
  have h2 : ∀ k < N, coeffAt (listSqTrunc N a) k = (p ^ 2).coeff k := fun k hk => by
    rw [pow_two]; exact coeffAt_listMulTrunc_poly ha ha hk
  have h4 : ∀ k < N, coeffAt (listSqTrunc N (listSqTrunc N a)) k = (p ^ 4).coeff k := fun k hk => by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact coeffAt_listMulTrunc_poly h2 h2 hk
  intro k hk
  unfold listPow8Trunc
  rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]
  exact coeffAt_listMulTrunc_poly h4 h4 hk

private lemma poly_sum_pow8_coeff (S : Finset ℤ) (c : ℤ → ℤ) (m : ℕ) :
    ((∑ z ∈ S, Polynomial.C (c z) * Polynomial.X ^ (z.natAbs ^ 2)) ^ 8).coeff m =
      ∑ x ∈ (Finset.univ.filter fun x : Fin 8 → S => ∑ i : Fin 8, (x i).1.natAbs ^ 2 = m),
        ∏ i : Fin 8, c (x i).1 := by
  have hpow : (∑ z ∈ S, Polynomial.C (c z) * Polynomial.X ^ (z.natAbs ^ 2)) ^ 8 =
      ∑ x : Fin 8 → S,
        Polynomial.C (∏ i : Fin 8, c (x i).1) *
          Polynomial.X ^ (∑ i : Fin 8, (x i).1.natAbs ^ 2) := by
    rw [← Finset.sum_coe_sort S, fin8_sum_pow_gen]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]
  rw [hpow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∑ i : Fin 8, (x i).1.natAbs ^ 2 = m
  · simp [hx]
  · simp [hx, Ne.symm hx]

private lemma t3Poly_pow8_coeff (m : ℕ) :
    ((t3Poly ^ 8).coeff m) =
      ((Finset.univ.filter fun x : Fin 8 → S_d8 => ∑ i : Fin 8, (x i).1.natAbs ^ 2 = m).card : ℤ) := by
  have ht3 : t3Poly = ∑ z ∈ S_d8, Polynomial.C (1 : ℤ) * Polynomial.X ^ (z.natAbs ^ 2) := by
    simp [t3Poly]
  rw [ht3, poly_sum_pow8_coeff S_d8 (fun _ => 1) m,
    Finset.sum_congr rfl (fun _ _ => Finset.prod_const_one), Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma t4Poly_pow8_coeff (m : ℕ) :
    ((t4Poly ^ 8).coeff m) =
      ∑ x ∈ (Finset.univ.filter fun x : Fin 8 → S_d8 => ∑ i : Fin 8, (x i).1.natAbs ^ 2 = m),
        (-1 : ℤ) ^ (∑ i : Fin 8, (x i).1.natAbs) := by
  have ht4 : t4Poly =
      ∑ z ∈ S_d8, Polynomial.C ((-1 : ℤ) ^ z.natAbs) * Polynomial.X ^ (z.natAbs ^ 2) := rfl
  rw [ht4, poly_sum_pow8_coeff S_d8 (fun z => (-1 : ℤ) ^ z.natAbs) m]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_pow_eq_pow_sum _ _ _

private lemma t2Poly_pow8_coeff (m : ℕ) :
    ((t2Poly ^ 8).coeff m) =
      ((Finset.univ.filter fun y : Fin 8 → S_sp => ∑ i : Fin 8, (y i).1.natAbs ^ 2 = m).card : ℤ) := by
  have ht2 : t2Poly = ∑ z ∈ S_sp, Polynomial.C (1 : ℤ) * Polynomial.X ^ (z.natAbs ^ 2) := by
    simp [t2Poly]
  rw [ht2, poly_sum_pow8_coeff S_sp (fun _ => 1) m,
    Finset.sum_congr rfl (fun _ _ => Finset.prod_const_one), Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma neg_one_pow_natAbs_sum (x : Fin 8 → S_d8) :
    (-1 : ℤ) ^ (∑ i : Fin 8, (x i).1.natAbs) =
      if (∑ i : Fin 8, (x i).1) % 2 = 0 then 1 else -1 := by
  have hsum : (∑ i : Fin 8, (x i).1.natAbs) % 2 = 0 ↔ (∑ i : Fin 8, (x i).1) % 2 = 0 := by
    have hz : (∑ i : Fin 8, ((x i).1.natAbs : ℤ) : ℤ) % 2 = (∑ i : Fin 8, (x i).1) % 2 := by
      have h1 : ∀ i : Fin 8, ((x i).1.natAbs : ℤ) - (x i).1 = 2 * (if (x i).1 < 0 then -(x i).1 else 0) := by
        intro i; split_ifs with h <;> omega
      have hs : ∑ i : Fin 8, ((x i).1.natAbs : ℤ) - ∑ i : Fin 8, (x i).1 =
          2 * ∑ i : Fin 8, (if (x i).1 < 0 then -(x i).1 else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => h1 i
      omega
    have hnat : ((∑ i : Fin 8, (x i).1.natAbs : ℕ) : ℤ) = ∑ i : Fin 8, ((x i).1.natAbs : ℤ) := by
      push_cast; rfl
    omega
  by_cases hp : (∑ i : Fin 8, (x i).1) % 2 = 0
  · have hn : 2 ∣ ∑ i : Fin 8, (x i).1.natAbs := Nat.dvd_of_mod_eq_zero (hsum.mpr hp)
    rcases hn with ⟨k, hk⟩
    simp only [hp, ite_true]
    rw [hk, pow_mul]; norm_num
  · have hodd : (∑ i : Fin 8, (x i).1.natAbs) % 2 = 1 := by
      have hne := mt hsum.mp hp; omega
    have hk : ∑ i : Fin 8, (x i).1.natAbs = 2 * ((∑ i : Fin 8, (x i).1.natAbs) / 2) + 1 := by omega
    simp only [hp, ite_false]
    rw [hk, pow_add, pow_mul, pow_one]; norm_num

private lemma S_sp_neg_mem {z : ℤ} (hz : z ∈ S_sp) : -z ∈ S_sp := by
  simp only [S_sp, Finset.mem_filter, Finset.mem_Icc] at hz ⊢
  refine ⟨⟨by omega, by omega⟩, by omega⟩

private lemma sp_half_card (m : ℕ) :
    2 * (Finset.univ.filter fun y : Fin 8 → S_sp =>
      ∑ i : Fin 8, (y i).1.natAbs ^ 2 = m ∧ (∑ i : Fin 8, (y i).1) % 4 = 0).card =
    (Finset.univ.filter fun y : Fin 8 → S_sp => ∑ i : Fin 8, (y i).1.natAbs ^ 2 = m).card := by
  let A := Finset.univ.filter fun y : Fin 8 → S_sp =>
    ∑ i : Fin 8, (y i).1.natAbs ^ 2 = m ∧ (∑ i : Fin 8, (y i).1) % 4 = 0
  let B := Finset.univ.filter fun y : Fin 8 → S_sp =>
    ∑ i : Fin 8, (y i).1.natAbs ^ 2 = m ∧ (∑ i : Fin 8, (y i).1) % 4 = 2
  let Tot := Finset.univ.filter fun y : Fin 8 → S_sp =>
    ∑ i : Fin 8, (y i).1.natAbs ^ 2 = m
  have hsum_even : ∀ y : Fin 8 → S_sp, ∑ i : Fin 8, (y i).1.natAbs ^ 2 = m →
      (∑ i : Fin 8, (y i).1) % 2 = 0 := by
    intro y _
    have h2 : ∀ i : Fin 8, ∃ k : ℤ, (y i).1 = 2 * k + 1 := fun i => by
      have hi := (Finset.mem_filter.mp (y i).2).2
      exact ⟨((y i).1 - 1) / 2, by omega⟩
    choose k hk using h2
    have htot : ∑ i : Fin 8, (y i).1 = 2 * (∑ i : Fin 8, k i) + 8 := by
      simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      norm_num
    omega
  have hunion : A ∪ B = Tot := by
    ext y
    simp only [A, B, Tot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hev := hsum_even y h
      have hmod4 : (∑ i : Fin 8, (y i).1) % 4 = 0 ∨ (∑ i : Fin 8, (y i).1) % 4 = 2 := by omega
      rcases hmod4 with h0 | h2
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h2⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hA hB
    simp only [A, B, Finset.mem_filter] at hA hB
    omega
  let flip0 : (Fin 8 → S_sp) → (Fin 8 → S_sp) := fun y i =>
    if i = 0 then ⟨-(y 0).1, S_sp_neg_mem (y 0).2⟩ else y i
  have hf0 : ∀ y : Fin 8 → S_sp, (flip0 y 0).1 = -(y 0).1 := fun _ => rfl
  have hfi : ∀ (y : Fin 8 → S_sp) (i : Fin 8), i ≠ 0 → (flip0 y i).1 = (y i).1 := by
    intro y i hi
    simp only [flip0, hi, ite_false]
  have hflip_sum : ∀ y : Fin 8 → S_sp,
      (∑ i : Fin 8, (flip0 y i).1) = (∑ i : Fin 8, (y i).1) - 2 * (y 0).1 := by
    intro y
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight, hf0,
      hfi y 1 (by decide), hfi y 2 (by decide), hfi y 3 (by decide), hfi y 4 (by decide),
      hfi y 5 (by decide), hfi y 6 (by decide), hfi y 7 (by decide)]
    ring
  have hflip_sq : ∀ y : Fin 8 → S_sp,
      ∑ i : Fin 8, (flip0 y i).1.natAbs ^ 2 = ∑ i : Fin 8, (y i).1.natAbs ^ 2 := by
    intro y
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight, hf0,
      hfi y 1 (by decide), hfi y 2 (by decide), hfi y 3 (by decide), hfi y 4 (by decide),
      hfi y 5 (by decide), hfi y 6 (by decide), hfi y 7 (by decide), Int.natAbs_neg]
  have hflip_invol : ∀ y : Fin 8 → S_sp, flip0 (flip0 y) = y := by
    intro y
    ext i
    by_cases hi : i = 0
    · subst hi; simp [flip0]
    · simp [flip0, hi]
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun y _ => flip0 y) ?_ ?_ ?_
    · intro y hy
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨(hflip_sq y).trans hy.1, ?_⟩
      rw [hflip_sum y]
      have hy0 := (Finset.mem_filter.mp (y 0).2).2
      omega
    · intro a _ b _ hab
      have := congrArg flip0 hab
      simpa [hflip_invol] using this
    · intro y hy
      refine ⟨flip0 y, ?_, hflip_invol y⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨(hflip_sq y).trans hy.1, ?_⟩
      rw [hflip_sum y]
      have hy0 := (Finset.mem_filter.mp (y 0).2).2
      omega
  change 2 * A.card = Tot.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hAB]
  omega

private lemma d8_splus_lists_check :
    ((List.range 7).map fun h =>
      (coeffAt (listPow8Trunc 49 t3List) (2 * h) + coeffAt (listPow8Trunc 49 t4List) (2 * h)) / 2) =
      [1, 112, 1136, 3136, 9328, 14112, 31808] ∧
    ((List.range 7).map fun h => coeffAt (listPow8Trunc 49 t2List) (8 * h) / 2) =
      [0, 128, 1024, 3584, 8192, 16128, 28672] ∧
    ((List.range 7).map fun h => coeffAt (thetaPFSeries 13) h) =
      [1, -16, 112, -448, 1136, -2016, 3136] ∧
    theta4FromPhi 25 = theta4FromSum 25 := by
  decide +kernel

/-- **Exact `E_8` `D_8 - S^+` Shell Match to `Theta_{P_F}(q) = theta_4(q)^8` Through `q^6` (`W3-3`):**
Proves `theta_4(q) = phi(q)^2 / phi(q^2)` matches `sum (-1)^n q^{n^2}` through `q^{24}`, and proves
from `Polynomial Z` factorization over `S_d8^8` and `S_sp^8` that `D_8(h) - S^+(h)` equals
`[q^h] theta_4(q)^8 = [1, -16, 112, -448, 1136, -2016, 3136]` for `h = 0..6`. -/
theorem E8_shell_counts_match_theta4_pow8 :
    theta4FromPhi 25 = theta4FromSum 25 ∧
    (∀ h < 7,
      let d8Cnt := ((Finset.univ.filter fun x : Fin 8 → S_d8 =>
        (∑ i : Fin 8, (x i).1) % 2 = 0 ∧ ∑ i : Fin 8, (x i).1.natAbs ^ 2 = 2 * h).card : ℤ)
      let spCnt := ((Finset.univ.filter fun y : Fin 8 → S_sp =>
        ∑ i : Fin 8, (y i).1.natAbs ^ 2 = 8 * h ∧ (∑ i : Fin 8, (y i).1) % 4 = 0).card : ℤ)
      d8Cnt - spCnt = coeffAt (thetaPFSeries 13) h) ∧
    ((List.range 7).map fun h => coeffAt (thetaPFSeries 13) h) =
      [1, -16, 112, -448, 1136, -2016, 3136] := by
  refine ⟨d8_splus_lists_check.2.2.2, ?_, d8_splus_lists_check.2.2.1⟩
  intro h hh
  have h2h : 2 * h < 49 := by omega
  have h8h : 8 * h < 49 := by omega
  have ht3 := listPow8_eq_poly8 coeffAt_t3List (2 * h) h2h
  have ht4 := listPow8_eq_poly8 coeffAt_t4List (2 * h) h2h
  have ht2 := listPow8_eq_poly8 coeffAt_t2List (8 * h) h8h
  rw [t3Poly_pow8_coeff] at ht3
  rw [t4Poly_pow8_coeff] at ht4
  rw [t2Poly_pow8_coeff] at ht2
  let T := Finset.univ.filter fun x : Fin 8 → S_d8 => ∑ i : Fin 8, (x i).1.natAbs ^ 2 = 2 * h
  let Te := T.filter fun x => (∑ i : Fin 8, (x i).1) % 2 = 0
  let To := T.filter fun x => (∑ i : Fin 8, (x i).1) % 2 ≠ 0
  have hTe : Te = Finset.univ.filter fun x : Fin 8 → S_d8 =>
      (∑ i : Fin 8, (x i).1) % 2 = 0 ∧ ∑ i : Fin 8, (x i).1.natAbs ^ 2 = 2 * h := by
    ext x; simp [Te, T, and_comm]
  have hsplit : T.card = Te.card + To.card := by
    have hu : Te ∪ To = T := by
      ext x; simp only [Te, To, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint Te To := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Te, To, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hsum4 : ∑ x ∈ T, (-1 : ℤ) ^ (∑ i : Fin 8, (x i).1.natAbs) = (Te.card : ℤ) - (To.card : ℤ) := by
    have hsplit_sum := Finset.sum_filter_add_sum_filter_not T (fun x => (∑ i : Fin 8, (x i).1) % 2 = 0)
      (fun x => (-1 : ℤ) ^ (∑ i : Fin 8, (x i).1.natAbs))
    have hs1 : ∑ x ∈ Te, (-1 : ℤ) ^ (∑ i : Fin 8, (x i).1.natAbs) = (Te.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [neg_one_pow_natAbs_sum]
      have hmx : (∑ i : Fin 8, (x i).1) % 2 = 0 := (Finset.mem_filter.mp (show x ∈ T.filter _ from hx)).2
      simp only [hmx, ite_true, Nat.cast_one]
    have hs2 : ∑ x ∈ To, (-1 : ℤ) ^ (∑ i : Fin 8, (x i).1.natAbs) = -(To.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [neg_one_pow_natAbs_sum]
      have hmx : (∑ i : Fin 8, (x i).1) % 2 ≠ 0 := (Finset.mem_filter.mp (show x ∈ T.filter _ from hx)).2
      simp only [hmx, ite_false, Nat.cast_one]
    change ∑ x ∈ T, _ = _
    rw [← hsplit_sum]
    change (∑ x ∈ Te, _) + (∑ x ∈ To, _) = _
    rw [hs1, hs2]; ring
  have hd8_eq : (Te.card : ℤ) =
      (coeffAt (listPow8Trunc 49 t3List) (2 * h) + coeffAt (listPow8Trunc 49 t4List) (2 * h)) / 2 := by
    rw [ht3, ht4, hsum4, hsplit]; push_cast; omega
  have hsp_eq : ((Finset.univ.filter fun y : Fin 8 → S_sp =>
      ∑ i : Fin 8, (y i).1.natAbs ^ 2 = 8 * h ∧ (∑ i : Fin 8, (y i).1) % 4 = 0).card : ℤ) =
      coeffAt (listPow8Trunc 49 t2List) (8 * h) / 2 := by
    rw [ht2]
    have hs := sp_half_card (8 * h)
    omega
  have hl1 : coeffAt [1, 112, 1136, 3136, 9328, 14112, 31808] h -
      coeffAt [0, 128, 1024, 3584, 8192, 16128, 28672] h =
      coeffAt [1, -16, 112, -448, 1136, -2016, 3136] h := by
    have : ∀ k < 7, coeffAt [1, 112, 1136, 3136, 9328, 14112, 31808] k -
        coeffAt [0, 128, 1024, 3584, 8192, 16128, 28672] k =
        coeffAt [1, -16, 112, -448, 1136, -2016, 3136] k := by decide +kernel
    exact this h hh
  have hd8_val : (coeffAt (listPow8Trunc 49 t3List) (2 * h) + coeffAt (listPow8Trunc 49 t4List) (2 * h)) / 2 =
      coeffAt [1, 112, 1136, 3136, 9328, 14112, 31808] h := by
    have hmap := congrArg (fun l => coeffAt l h) d8_splus_lists_check.1
    simpa [coeffAt, List.getD_eq_getElem, hh] using hmap
  have hsp_val : coeffAt (listPow8Trunc 49 t2List) (8 * h) / 2 =
      coeffAt [0, 128, 1024, 3584, 8192, 16128, 28672] h := by
    have hmap := congrArg (fun l => coeffAt l h) d8_splus_lists_check.2.1
    simpa [coeffAt, List.getD_eq_getElem, hh] using hmap
  have hth_val : coeffAt [1, -16, 112, -448, 1136, -2016, 3136] h = coeffAt (thetaPFSeries 13) h := by
    have hmap := congrArg (fun l => coeffAt l h) d8_splus_lists_check.2.2.1
    simpa [coeffAt, List.getD_eq_getElem, hh] using hmap.symm
  dsimp only
  rw [← hTe, hd8_eq, hsp_eq, hd8_val, hsp_val, hl1, hth_val]

/-! ### §2D `L = 0, 1, 2, 3` Peterson Supertrace Series & `s_{10}` Duality (`W3-3`) -/

/-- `L = 1` Kac-Moody string function `Z1_str(q) = Theta_{P_F}(q) / phi(q)^8`. -/
def Z1_strSeries (N : ℕ) : List ℤ :=
  listMulTrunc N (thetaPFSeries N) (etaInv8Series N)

/-- `L = 2` Peterson generating factor `G(q^2) = (1 - phi(q^2) / phi(q^4)) / q^2`. -/
def G_q2Series (N : ℕ) : List ℤ :=
  let M := N + 2
  let p2 := dilateSeries 2 M (phiSeries M)
  let p4 := dilateSeries 4 M (phiSeries M)
  shiftLeft 2 (listSub unitSeries (listMulTrunc M p2 (listInvTrunc M p4)))

/-- `L = 2` Peterson root multiplicity `mult_2(m)` (`m = -1..7`). -/
def mult2Series (N : ℕ) : List ℤ :=
  listMulTrunc N (G_q2Series N) (etaInv8Series N)

/-- `L = 2` supertrace function `A(q) = G(q^2) * Theta_{P_F}(q) / phi(q)^8`. -/
def A_L2Series (N : ℕ) : List ℤ :=
  listMulTrunc N (G_q2Series N) (Z1_strSeries N)

/-- `L = 2` supertrace coefficient `b_{L=2}(f) = [q^{2 f + 1}] A(q)`. -/
def b_L2 (f : ℕ) : ℤ := coeffAt (A_L2Series 24) (2 * f + 1)

private lemma Z1_L2_series_check :
    Z1_strSeries 12 = [1, -8, 28, -64, 134, -288, 568, -1024, 1809, -3152, 5316, -8704] ∧
    Z1_strSeries 12 = listPow8Trunc 12 (oddProdSeries 12) ∧
    (mult2Series 12).take 9 = [1, 8, 44, 192, 727, 2472, 7747, 22712, 63020] ∧
    ((List.range 11).map b_L2) =
      [-8, -64, -296, -1080, -3384, -9496, -24568, -59584, -137048, -301600, -639128] ∧
    (∀ k : Fin 12,
      0 < (-1 : ℤ) ^ k.val * coeffAt (Z1_strSeries 12) k.val) ∧
    (∀ f : Fin 11, b_L2 f.val < 0) := by
  decide +kernel

/-- **All-Orders `L = 1` Sign Alternation (`Polynomial Z` proof for every `f >= -1`):**
For every `M : ℕ`, `prodOddPlus8 M = prod_{m=0}^M (1 + X^{2m+1})^8` and
`prodOddMinus8 M = prod_{m=0}^M (1 - X^{2m+1})^8`.
Every coefficient of `prodOddPlus8 M` is nonnegative, strictly positive for `k <= 8 * (M + 1)`
(covering every stabilized degree `k <= 2 * M + 1`), and `(prodOddMinus8 M).coeff k = (-1)^k * (prodOddPlus8 M).coeff k`. -/
noncomputable def prodOddPlus8 : ℕ → Polynomial ℤ
  | 0 => (1 + Polynomial.X) ^ 8
  | M + 1 => prodOddPlus8 M * (1 + Polynomial.X ^ (2 * M + 3)) ^ 8

noncomputable def prodOddMinus8 : ℕ → Polynomial ℤ
  | 0 => (1 - Polynomial.X) ^ 8
  | M + 1 => prodOddMinus8 M * (1 - Polynomial.X ^ (2 * M + 3)) ^ 8

private lemma poly_comp_neg_X_coeff (p : Polynomial ℤ) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : ℤ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      have hneg : (-Polynomial.X : Polynomial ℤ) ^ n = Polynomial.C ((-1 : ℤ) ^ n) * Polynomial.X ^ n := by
        induction n with
        | zero => simp
        | succ k ih =>
            rw [pow_succ, ih, pow_succ, map_mul, Polynomial.C_neg, map_one]
            ring
      rw [hneg, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs with hkn
      · subst hkn; ring
      · ring

private lemma prodOddMinus_eq_comp (M : ℕ) :
    prodOddMinus8 M = (prodOddPlus8 M).comp (-Polynomial.X) := by
  induction M with
  | zero =>
      simp [prodOddMinus8, prodOddPlus8, sub_eq_add_neg]
  | succ M ih =>
      simp only [prodOddMinus8, prodOddPlus8, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp, ih]
      have hpow : (-Polynomial.X : Polynomial ℤ) ^ (2 * M + 3) = -(Polynomial.X ^ (2 * M + 3)) := by
        rw [neg_eq_neg_one_mul, mul_pow, show (-1 : Polynomial ℤ) ^ (2 * M + 3) = -1 by
          rw [show 2 * M + 3 = 2 * (M + 1) + 1 by omega, pow_add, pow_mul]; norm_num]
        ring
      rw [hpow, ← sub_eq_add_neg]

private lemma mul_one_add_Xpow_pos (p : Polynomial ℤ) (B d : ℕ) (_hd : 1 ≤ d) (hBd : d ≤ B + 1)
    (hnn : ∀ k : ℕ, 0 ≤ p.coeff k) (hpos : ∀ k ≤ B, 0 < p.coeff k) :
    (∀ k : ℕ, 0 ≤ (p * (1 + Polynomial.X ^ d)).coeff k) ∧
    (∀ k ≤ B + d, 0 < (p * (1 + Polynomial.X ^ d)).coeff k) := by
  have hcoeff : ∀ k : ℕ, (p * (1 + Polynomial.X ^ d)).coeff k =
      p.coeff k + (if d ≤ k then p.coeff (k - d) else 0) := by
    intro k
    rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [hcoeff]
    split_ifs
    · linarith [hnn k, hnn (k - d)]
    · linarith [hnn k]
  · rw [hcoeff]
    by_cases hkB : k ≤ B
    · have h1 : 0 < p.coeff k := hpos k hkB
      split_ifs
      · linarith [hnn (k - d)]
      · linarith
    · have hdk : d ≤ k := by omega
      have hkdB : k - d ≤ B := by omega
      have h1 := hnn k
      have h2 := hpos (k - d) hkdB
      simp only [hdk, ite_true]
      linarith

private lemma mul_one_add_Xpow_pow8_pos (p : Polynomial ℤ) (B d : ℕ) (hd : 1 ≤ d) (hBd : d ≤ B + 1)
    (hnn : ∀ k : ℕ, 0 ≤ p.coeff k) (hpos : ∀ k ≤ B, 0 < p.coeff k) :
    (∀ k : ℕ, 0 ≤ (p * (1 + Polynomial.X ^ d) ^ 8).coeff k) ∧
    (∀ k ≤ B + 8 * d, 0 < (p * (1 + Polynomial.X ^ d) ^ 8).coeff k) := by
  have step : ∀ (n : ℕ) (q : Polynomial ℤ) (Bq : ℕ), d ≤ Bq + 1 →
      (∀ k, 0 ≤ q.coeff k) → (∀ k ≤ Bq, 0 < q.coeff k) →
      (∀ k, 0 ≤ (q * (1 + Polynomial.X ^ d) ^ n).coeff k) ∧
      (∀ k ≤ Bq + n * d, 0 < (q * (1 + Polynomial.X ^ d) ^ n).coeff k) := by
    intro n
    induction n with
    | zero =>
        intro q Bq _ hqnn hqpos
        simpa using ⟨hqnn, hqpos⟩
    | succ n ih =>
        intro q Bq hqBd hqnn hqpos
        have h1 := mul_one_add_Xpow_pos q Bq d hd hqBd hqnn hqpos
        have ih1 := ih (q * (1 + Polynomial.X ^ d)) (Bq + d) (by omega) h1.1 h1.2
        have hassoc : q * (1 + Polynomial.X ^ d) ^ (n + 1) =
            (q * (1 + Polynomial.X ^ d)) * (1 + Polynomial.X ^ d) ^ n := by ring
        have hmul : (n + 1) * d = d + n * d := by ring
        rw [hassoc]
        refine ⟨ih1.1, fun k hk => ih1.2 k (by omega)⟩
  exact step 8 p B hBd hnn hpos

theorem L1_all_orders_alternating_sign (M : ℕ) :
    (∀ k : ℕ, 0 ≤ (prodOddPlus8 M).coeff k) ∧
    (∀ k ≤ 8 * (M + 1), 0 < (prodOddPlus8 M).coeff k) ∧
    (∀ k ≤ 8 * (M + 1),
      (prodOddMinus8 M).coeff k = (-1 : ℤ) ^ k * (prodOddPlus8 M).coeff k ∧
      0 < (-1 : ℤ) ^ k * (prodOddMinus8 M).coeff k) := by
  have hmain : ∀ m : ℕ,
      (∀ k : ℕ, 0 ≤ (prodOddPlus8 m).coeff k) ∧
      (∀ k ≤ 8 * (m + 1), 0 < (prodOddPlus8 m).coeff k) := by
    intro m
    induction m with
    | zero =>
        have h1nn : ∀ k : ℕ, 0 ≤ (1 : Polynomial ℤ).coeff k := fun k => by
          rw [Polynomial.coeff_one]; split_ifs <;> norm_num
        have h1pos : ∀ k ≤ 0, 0 < (1 : Polynomial ℤ).coeff k := fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0; simp
        have h0 := mul_one_add_Xpow_pow8_pos 1 0 1 (by omega) (by omega) h1nn h1pos
        simpa [prodOddPlus8] using h0
    | succ m ih =>
        have ih_pos : ∀ k ≤ 8 * (m + 1), 0 < (prodOddPlus8 m).coeff k := ih.2
        have hBd : 2 * m + 3 ≤ 8 * (m + 1) + 1 := by omega
        have hs := mul_one_add_Xpow_pow8_pos (prodOddPlus8 m) (8 * (m + 1)) (2 * m + 3)
          (by omega) hBd ih.1 ih_pos
        refine ⟨hs.1, fun k hk => hs.2 k (by omega)⟩
  obtain ⟨hnn, hpos⟩ := hmain M
  refine ⟨hnn, hpos, fun k hk => ?_⟩
  have hc : (prodOddMinus8 M).coeff k = (-1 : ℤ) ^ k * (prodOddPlus8 M).coeff k := by
    rw [prodOddMinus_eq_comp, poly_comp_neg_X_coeff]
  refine ⟨hc, ?_⟩
  rw [hc, ← mul_assoc, ← mul_pow]
  norm_num
  exact hpos k hk

/-- Canonical `E_{10}` web embedding `makeV10 x L f = embed10 x + (L + f) * delta10Vec + L * e_9`. -/
def makeV10 (x : Fin 8 → ℤ) (L f : ℤ) : Fin 10 → ℤ :=
  embed10 x + (L + f) • delta10Vec + L • eVec 10 9

private lemma fin10_sum_eq (g : Fin 10 → ℤ) :
    ∑ i : Fin 10, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

private lemma embed10_lt (x : Fin 8 → ℤ) (k : Fin 10) (hk : k.val < 8) :
    embed10 x k = x ⟨k.val, hk⟩ := by
  unfold embed10
  split_ifs
  rfl

private lemma embed10_lt_eq (x : Fin 8 → ℤ) (k : Fin 10) (j : Fin 8) (h : k.val = j.val) :
    embed10 x k = x j := by
  have hk : k.val < 8 := h ▸ j.isLt
  rw [embed10_lt x k hk]
  exact congrArg x (Fin.ext h)

private lemma embed10_ge (x : Fin 8 → ℤ) (k : Fin 10) (hk : 8 ≤ k.val) :
    embed10 x k = 0 := by
  unfold embed10
  split_ifs
  · omega
  · rfl

private lemma delta10_e9_coords :
    (delta10Vec 0 = 2 ∧ delta10Vec 1 = 3 ∧ delta10Vec 2 = 4 ∧ delta10Vec 3 = 6 ∧
     delta10Vec 4 = 5 ∧ delta10Vec 5 = 4 ∧ delta10Vec 6 = 3 ∧ delta10Vec 7 = 2 ∧
     delta10Vec 8 = 1 ∧ delta10Vec 9 = 0) ∧
    (eVec 10 9 0 = 0 ∧ eVec 10 9 1 = 0 ∧ eVec 10 9 2 = 0 ∧ eVec 10 9 3 = 0 ∧
     eVec 10 9 4 = 0 ∧ eVec 10 9 5 = 0 ∧ eVec 10 9 6 = 0 ∧ eVec 10 9 7 = 0 ∧
     eVec 10 9 8 = 0 ∧ eVec 10 9 9 = 1) := by
  decide

private lemma makeV10_coord (x : Fin 8 → ℤ) (L f : ℤ) :
    makeV10 x L f 0 = x 0 + 2 * (L + f) ∧
    makeV10 x L f 1 = x 1 + 3 * (L + f) ∧
    makeV10 x L f 2 = x 2 + 4 * (L + f) ∧
    makeV10 x L f 3 = x 3 + 6 * (L + f) ∧
    makeV10 x L f 4 = x 4 + 5 * (L + f) ∧
    makeV10 x L f 5 = x 5 + 4 * (L + f) ∧
    makeV10 x L f 6 = x 6 + 3 * (L + f) ∧
    makeV10 x L f 7 = x 7 + 2 * (L + f) ∧
    makeV10 x L f 8 = L + f ∧
    makeV10 x L f 9 = L := by
  obtain ⟨hd, he⟩ := delta10_e9_coords
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_lt_eq x 0 0 rfl, hd.1, he.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_lt_eq x 1 1 rfl, hd.2.1, he.2.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_lt_eq x 2 2 rfl, hd.2.2.1, he.2.2.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_lt_eq x 3 3 rfl, hd.2.2.2.1, he.2.2.2.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_lt_eq x 4 4 rfl, hd.2.2.2.2.1, he.2.2.2.2.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_lt_eq x 5 5 rfl, hd.2.2.2.2.2.1, he.2.2.2.2.2.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_lt_eq x 6 6 rfl, hd.2.2.2.2.2.2.1, he.2.2.2.2.2.2.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_lt_eq x 7 7 rfl, hd.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_ge x 8 (by decide), hd.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1]; ring
  · simp only [makeV10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embed10_ge x 9 (by decide), hd.2.2.2.2.2.2.2.2.2, he.2.2.2.2.2.2.2.2.2]; ring

private lemma pairE10_eq_c10 (u v : Fin 10 → ℤ) :
    pairE 10 u v =
      2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 +
           u 5 * v 5 + u 6 * v 6 + u 7 * v 7 + u 8 * v 8 + u 9 * v 9) -
      (u 0 * v 2 + u 2 * v 0 + u 1 * v 3 + u 3 * v 1 + u 2 * v 3 + u 3 * v 2 +
       u 3 * v 4 + u 4 * v 3 + u 4 * v 5 + u 5 * v 4 + u 5 * v 6 + u 6 * v 5 +
       u 6 * v 7 + u 7 * v 6 + u 7 * v 8 + u 8 * v 7 + u 8 * v 9 + u 9 * v 8) := by
  rw [← pair10_eq_pairE10, pair10, dotProduct, fin10_sum_eq]
  simp only [Matrix.mulVec, dotProduct, fin10_sum_eq, C10lit]
  simp
  ring

/-- **`s_{10}` Duality Symmetry on `E_{10}` Web Coordinates (`W3-3`, `CRY-134`):**
`sE 10 9` preserves `pairE 10`, preserves `IsRoot (cartanE 10)`, swaps `(L, f) <-> (f, L)` on
`makeV10 x L f`, preserves `P_F` and `P_D8` parities (`delta 5 = 4`, `delta 0 = 2` even),
and forces zero roots for `L * f <= -2` (e.g. `(3, -1)` and `(2, -1)`), explaining `L = 3` vs `L = 1`. -/
theorem s10_web_duality (u v : Fin 10 → ℤ) (x : Fin 8 → ℤ) (L f : ℤ) :
    pairE 10 (sE 10 9 u) (sE 10 9 v) = pairE 10 u v ∧
    sE 10 9 (makeV10 x L f) = makeV10 x f L ∧
    (IsRoot (cartanE 10) (makeV10 x L f) ↔ IsRoot (cartanE 10) (makeV10 x f L)) ∧
    nrmE 10 (makeV10 x L f) = pair8 x x - 2 * L * f ∧
    (makeV10 x L f) 5 % 2 = x 5 % 2 ∧
    (makeV10 x L f) 0 % 2 = x 0 % 2 ∧
    (L * f ≤ -2 → 4 ≤ nrmE 10 (makeV10 x L f) ∧ nrmE 10 (makeV10 x L f) ≠ 2 ∧
      nrmE 10 (makeV10 x L f) ≠ 0) := by
  have hpair : pairE 10 (sE 10 9 u) (sE 10 9 v) = pairE 10 u v :=
    ThreeGenerations.sE_preserves_pairE 10 9 u v
  rcases makeV10_coord x L f with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases makeV10_coord x f L with ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have hpe : pairE 10 (makeV10 x L f) (eVec 10 9) = L - f := by
    rw [pairE10_eq_c10]
    simp [eVec]
    rw [h8, h9]
    ring
  have hswap : sE 10 9 (makeV10 x L f) = makeV10 x f L := by
    unfold sE
    rw [hpe]
    ext i
    rcases fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [eVec]
    · rw [h0, g0]; ring
    · rw [h1, g1]; ring
    · rw [h2, g2]; ring
    · rw [h3, g3]; ring
    · rw [h4, g4]; ring
    · rw [h5, g5]; ring
    · rw [h6, g6]; ring
    · rw [h7, g7]; ring
    · rw [h8, g8]; ring
    · rw [h9, g9]; ring
  have hroot : IsRoot (cartanE 10) (makeV10 x L f) ↔ IsRoot (cartanE 10) (makeV10 x f L) := by
    constructor
    · intro h
      rw [← hswap, sE_eq_refl]
      exact IsRoot.refl 9 h
    · intro h
      have hr := IsRoot.refl 9 h
      rw [← hswap, ← sE_eq_refl 10 9, sE_invol 10 9] at hr
      exact hr
  have hnrm : nrmE 10 (makeV10 x L f) = pair8 x x - 2 * L * f := by
    rw [nrmE, pairE10_eq_c10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    simp [pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    ring
  have hp5 : (makeV10 x L f) 5 % 2 = x 5 % 2 := by
    rw [h5]; omega
  have hp0 : (makeV10 x L f) 0 % 2 = x 0 % 2 := by
    rw [h0]; omega
  have hneg : L * f ≤ -2 → 4 ≤ nrmE 10 (makeV10 x L f) ∧ nrmE 10 (makeV10 x L f) ≠ 2 ∧
      nrmE 10 (makeV10 x L f) ≠ 0 := by
    intro hLf
    have hnn := (four_mul_pair8_eq_wire_sq x).2
    rw [hnrm, mul_assoc 2 L f]
    have hge4 : 4 ≤ pair8 x x - 2 * (L * f) := by linarith
    exact ⟨hge4, by omega, by omega⟩
  exact ⟨hpair, hswap, hroot, hnrm, hp5, hp0, hneg⟩

/-- **`E_9` (`L = 0`) Frame-Independent `-8` Supertrace (`W3-3`):**
For every frame `f : Z`, `makeV10 x 0 f` preserves `nrmE 10 (makeV10 x 0 f) = pair8 x x` and
both `P_F` and `P_D8` parities, so every `E_9` frame `f >= 0` carries `112 B - 128 F` roots plus
`8` Cartan bosons giving `N_B - N_F = -8`. -/
theorem E9_all_frames_parity_constant (x : Fin 8 → ℤ) (f : ℤ) :
    nrmE 10 (makeV10 x 0 f) = pair8 x x ∧
    (makeV10 x 0 f) 5 % 2 = x 5 % 2 ∧
    (makeV10 x 0 f) 0 % 2 = x 0 % 2 := by
  obtain ⟨_, _, _, hnrm, hp5, hp0, _⟩ := s10_web_duality (makeV10 x 0 f) 0 x 0 f
  rw [mul_zero, zero_mul, sub_zero] at hnrm
  exact ⟨hnrm, hp5, hp0⟩

/-- **Section 2 Theorem (`E8_PF_D8_ParityEquivalence_And_E10_PetersonSupertraceDichotomy`):**
1. `E_8` `112 B` vs `128 F` roots (plus `+8` Cartan integer offset giving `N_B - N_F = -8`) and
   `7 : 8` (`28 : 32`) quadratic design for BOTH `P_F` and `D_8`, plus the all-orders `W(E_8)`
   isometry `wD8toPF` on `Z^8`.
2. `theta_4(q) = phi(q)^2 / phi(q^2)` matched to `E_8` `D_8 - S^+` shells `[1, -16, 112, -448, 1136, -2016, 3136]`.
3. Truncated integer `q`-series evaluation of the textbook Kac-Moody/Peterson supertrace dichotomy:
   `L = 0` (`-8`), `L = 1` alternating `(-1)^{f+1}` (`1, -8, 28, -64, 134, -288, 568, -1024, 1809, -3152, 5316, -8704`
   in `Z1_strSeries 12`, with all-orders `(-1)^k` sign alternation proved on `prodOddMinus8 M`),
   `L = 2` strictly negative for `f = 0..10` (`-8, -64, -296, -1080, -3384, -9496, -24568, -59584, -137048, -301600, -639128`),
   and `s_{10}` duality exchanging `(L, f) <-> (f, L)` (`L = 3` multiplicity transfer at `f = 0, 1, 2` relies on external Weyl invariance). -/
theorem E8_PF_D8_ParityEquivalence_And_E10_PetersonSupertraceDichotomy :
    (pfPlusRoots.length = 112 ∧ pfMinusRoots.length = 128 ∧
     d8BosonRoots.length = 112 ∧ d8FermionRoots.length = 128 ∧
     (112 + 8 : ℤ) - 128 = -8) ∧
    (∀ v : Fin 8 → ℝ,
      (pfPlusRoots.map fun r => (pair8R v r) ^ 2).sum = 28 * q8R v ∧
      (pfMinusRoots.map fun r => (pair8R v r) ^ 2).sum = 32 * q8R v ∧
      (d8BosonRoots.map fun r => (pair8R v r) ^ 2).sum = 28 * q8R v ∧
      (d8FermionRoots.map fun r => (pair8R v r) ^ 2).sum = 32 * q8R v) ∧
    (∀ x y : Fin 8 → ℤ,
      wPFtoD8 (wD8toPF x) = x ∧ wD8toPF (wPFtoD8 x) = x ∧
      pair8 (wD8toPF x) (wD8toPF y) = pair8 x y ∧ (wD8toPF x) 5 % 2 = x 0 % 2) ∧
    (theta4FromPhi 25 = theta4FromSum 25 ∧
      ((List.range 7).map fun h => coeffAt (thetaPFSeries 13) h) =
        [1, -16, 112, -448, 1136, -2016, 3136] ∧
      ∀ h < 7,
        let d8Cnt := ((Finset.univ.filter fun x : Fin 8 → S_d8 =>
          (∑ i : Fin 8, (x i).1) % 2 = 0 ∧ ∑ i : Fin 8, (x i).1.natAbs ^ 2 = 2 * h).card : ℤ)
        let spCnt := ((Finset.univ.filter fun y : Fin 8 → S_sp =>
          ∑ i : Fin 8, (y i).1.natAbs ^ 2 = 8 * h ∧ (∑ i : Fin 8, (y i).1) % 4 = 0).card : ℤ)
        d8Cnt - spCnt = coeffAt (thetaPFSeries 13) h) ∧
    (Z1_strSeries 12 = [1, -8, 28, -64, 134, -288, 568, -1024, 1809, -3152, 5316, -8704] ∧
      Z1_strSeries 12 = listPow8Trunc 12 (oddProdSeries 12) ∧
      (∀ k : Fin 12, 0 < (-1 : ℤ) ^ k.val * coeffAt (Z1_strSeries 12) k.val) ∧
      (∀ M : ℕ, ∀ k ≤ 8 * (M + 1),
        0 < (-1 : ℤ) ^ k * (prodOddMinus8 M).coeff k)) ∧
    ((mult2Series 12).take 9 = [1, 8, 44, 192, 727, 2472, 7747, 22712, 63020] ∧
      ((List.range 11).map b_L2) =
        [-8, -64, -296, -1080, -3384, -9496, -24568, -59584, -137048, -301600, -639128] ∧
      ∀ f : Fin 11, b_L2 f.val < 0) ∧
    (∀ u v : Fin 10 → ℤ, ∀ x : Fin 8 → ℤ, ∀ L f : ℤ,
      pairE 10 (sE 10 9 u) (sE 10 9 v) = pairE 10 u v ∧
      sE 10 9 (makeV10 x L f) = makeV10 x f L ∧
      (IsRoot (cartanE 10) (makeV10 x L f) ↔ IsRoot (cartanE 10) (makeV10 x f L)) ∧
      (L * f ≤ -2 → nrmE 10 (makeV10 x L f) ≠ 2 ∧ nrmE 10 (makeV10 x L f) ≠ 0)) := by
  obtain ⟨hpf_112, hpf_128, hd8_112, hd8_128⟩ := d8_pf_counts_check
  obtain ⟨h4phi, hsh, hth⟩ := E8_shell_counts_match_theta4_pow8
  refine ⟨⟨hpf_112, hpf_128, hd8_112, hd8_128, by norm_num⟩, ?_, wD8toPF_all_orders_equiv,
    ⟨h4phi, hth, hsh⟩, ?_, ?_, ?_⟩
  · intro v
    have hpf := e8_spherical_2design v
    have hd8 := d8_spherical_2design v
    exact ⟨hpf.2.2.2.2.1, hpf.2.2.2.1, hd8.1, hd8.2⟩
  · refine ⟨Z1_L2_series_check.1, Z1_L2_series_check.2.1, Z1_L2_series_check.2.2.2.2.1, ?_⟩
    intro M k hk
    exact ((L1_all_orders_alternating_sign M).2.2 k hk).2
  · exact ⟨Z1_L2_series_check.2.2.1, Z1_L2_series_check.2.2.2.1, Z1_L2_series_check.2.2.2.2.2⟩
  · intro u v x L f
    obtain ⟨h1, h2, h3, _, _, _, h7⟩ := s10_web_duality u v x L f
    exact ⟨h1, h2, h3, fun hLf => ⟨(h7 hLf).2.1, (h7 hLf).2.2⟩⟩


/-! ## §3 `E_{10}` Symmetric `(126bar, 10)` Diagonal Real Roots, Rank-1 `(0, 0, m)` Lift, Exact Georgi-Jarlskog `-3`, & Seesaw Separation (`W4-1`, `CRY-156`, `CRY-358`) -/

/-- Canonical SM-singlet `nu^c_i` root (`isSpecies 1`) in `copy1, copy2, copy3`. -/
def nuC1 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0]
def nuC2 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 1, 0]
def nuC3 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 1, 1]

def nuCOf : Fin 3 → (Fin 8 → ℤ)
  | 0 => nuC1
  | 1 => nuC2
  | 2 => nuC3

def copyListOf : Fin 3 → List (Fin 8 → ℤ)
  | 0 => EdgeAxes.copy1
  | 1 => EdgeAxes.copy2
  | 2 => EdgeAxes.copy3

/-- The `3` diagonal `-(2 * nu^c_i)` `E_{10}` real roots at `(L, f) = (1, 3)` (`i = 1, 2, 3`). -/
def nuCDiag13 (i : Fin 3) : Fin 10 → ℤ :=
  makeV10 (-((2 : ℤ) • nuCOf i)) 1 3

/-- Copy-3 diagonal `(126bar, 10)` `H_u` `E_{10}` timelike imaginary weight at `(1, 3)`
(`a3FamLabels10 = ![0, -2, 2]`, `nrmE 10 = -2`), differing from `nuCDiag13` by `4` in `nrmE 10`
(while `Hu_126_16L k` and `Hd_126_16L k` in §3B cover all `3` copies as `16 x 16` matrices). -/
def hu126Diag13 : Fin 10 → ℤ :=
  makeV10 (![-1, -2, -2, -3, -2, -2, -2, -2]) 1 3

/-- `A_3` family Dynkin projection and `4 * ||w_{D_5}||^2` quadratic form on `E_{10}`. -/
def negTheta8_10 : Fin 10 → ℤ := ![-2, -3, -4, -6, -5, -4, -3, -2, 0, 0]

def a3FamLabels10 (v : Fin 10 → ℤ) : Fin 3 → ℤ :=
  ![pairE 10 v (eVec 10 6), pairE 10 v (eVec 10 7), pairE 10 v negTheta8_10]

abbrev d5Norm4_E10 (p : Fin 5 → ℤ) : ℤ := d5Norm4 p

private def steps_nuCDiag0_to_l10_126 : List (Fin 10) :=
  [4, 3, 1, 2, 0, 3, 2, 4, 3, 6, 5, 4, 7, 6, 5, 9, 8, 7, 6]

private lemma nuCDiag0_to_l10_126_check :
    steps_nuCDiag0_to_l10_126.foldl (fun l k => reflL (cartanE 10) k l)
      [8, 12, 16, 24, 20, 14, 12, 8, 4, 1] = [6, 10, 12, 18, 14, 10, 9, 7, 5, 3] := by
  decide +kernel

private lemma nuC_unique_chk :
    (∀ i : Fin 3, nuCOf i ∈ copyListOf i ∧ isSpecies 1 (nuCOf i) = true) ∧
    (∀ i : Fin 3, ∀ r ∈ copyListOf i, isSpecies 1 r = true ↔ r = nuCOf i) := by
  decide +kernel

private lemma nuCDiag13_props_chk :
    nuCDiag13 0 = ![8, 12, 16, 24, 20, 14, 12, 8, 4, 1] ∧
    nuCDiag13 1 = sE 10 6 (nuCDiag13 0) ∧
    nuCDiag13 2 = sE 10 7 (nuCDiag13 1) ∧
    (∀ i : Fin 3,
      nuCDiag13 i 9 = 1 ∧ nuCDiag13 i 8 - nuCDiag13 i 9 = 3 ∧
      nrmE 10 (nuCDiag13 i) = 2 ∧
      d5Labels10 (nuCDiag13 i) = ![0, 0, 0, 0, 2]) ∧
    a3FamLabels10 (nuCDiag13 0) = ![2, 0, 0] ∧
    a3FamLabels10 (nuCDiag13 1) = ![-2, 2, 0] ∧
    a3FamLabels10 (nuCDiag13 2) = ![0, -2, 2] ∧
    (d5Labels10 hu126Diag13 = ![0, -1, 0, 0, 1] ∧
     a3FamLabels10 hu126Diag13 = ![0, -2, 2] ∧
     d5Norm4_E10 ![0, -1, 0, 0, 1] = 4 ∧
     d5Norm4_E10 ![0, 1, 0, 0, -1] = 4 ∧
     d5Norm4_E10 ![0, 0, 0, 0, 2] = 20 ∧
     nrmE 10 hu126Diag13 = -2) := by
  decide +kernel

/-- Real-root certification for all `3` diagonal `(126bar, 10)` `nu^c_i nu^c_i` states at `(1, 3)`. -/
theorem E10_126bar_diagonal_nuC_real_roots :
    (∀ i : Fin 3,
      nuCOf i ∈ copyListOf i ∧
      (∀ r ∈ copyListOf i, isSpecies 1 r = true ↔ r = nuCOf i) ∧
      IsRoot (cartanE 10) (nuCDiag13 i) ∧
      nrmE 10 (nuCDiag13 i) = 2 ∧
      nuCDiag13 i 9 = 1 ∧ nuCDiag13 i 8 - nuCDiag13 i 9 = 3 ∧
      d5Labels10 (nuCDiag13 i) = ![0, 0, 0, 0, 2]) ∧
    a3FamLabels10 (nuCDiag13 0) = ![2, 0, 0] ∧
    a3FamLabels10 (nuCDiag13 1) = ![-2, 2, 0] ∧
    a3FamLabels10 (nuCDiag13 2) = ![0, -2, 2] ∧
    (d5Norm4_E10 ![0, 0, 0, 0, 2] - d5Norm4_E10 ![0, -1, 0, 0, 1] = 16 ∧
     nrmE 10 hu126Diag13 = -2) := by
  have hr_tgt : IsRoot (cartanE 10) v_l10_126 := by
    rw [← C10lit_eq_cartanE10]
    exact E10_RealRoot_SO10_126_WeylDescent.2.2.2.2.1.2.1
  have hr0 : IsRoot (cartanE 10) (nuCDiag13 0) :=
    isRoot_of_reflL_descent_to 10 (nuCDiag13 0) v_l10_126 hr_tgt
      [8, 12, 16, 24, 20, 14, 12, 8, 4, 1] [6, 10, 12, 18, 14, 10, 9, 7, 5, 3]
      (by rw [nuCDiag13_props_chk.1]; decide) (by decide)
      steps_nuCDiag0_to_l10_126 nuCDiag0_to_l10_126_check
  have hr1 : IsRoot (cartanE 10) (nuCDiag13 1) := by
    rw [nuCDiag13_props_chk.2.1, sE_eq_refl]
    exact IsRoot.refl 6 hr0
  have hr2 : IsRoot (cartanE 10) (nuCDiag13 2) := by
    rw [nuCDiag13_props_chk.2.2.1, sE_eq_refl]
    exact IsRoot.refl 7 hr1
  have hroots : ∀ i : Fin 3, IsRoot (cartanE 10) (nuCDiag13 i) := fun i => by
    fin_cases i
    · exact hr0
    · exact hr1
    · exact hr2
  refine ⟨fun i => ⟨(nuC_unique_chk.1 i).1, nuC_unique_chk.2 i, hroots i, ?_⟩,
    nuCDiag13_props_chk.2.2.2.2.1, nuCDiag13_props_chk.2.2.2.2.2.1,
    nuCDiag13_props_chk.2.2.2.2.2.2.1, ?_⟩
  · have hp := nuCDiag13_props_chk.2.2.2.1 i
    exact ⟨hp.2.2.1, hp.1, hp.2.1, hp.2.2.2⟩
  · have hhu := nuCDiag13_props_chk.2.2.2.2.2.2.2
    refine ⟨?_, hhu.2.2.2.2.2⟩
    rw [hhu.2.2.2.2.1, hhu.2.2.1]
    norm_num

/-- Symmetric rank-1 `(126bar, 10)` `H_{33}` Yukawa texture `Y126_diag m = diag(0, 0, m)`. -/
def Y126_diag (m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0, 0, m]

/-- **Symmetric Rank-1 `(0, 0, m)` Lift vs `E_8` Skew `(10, 6)` Rank-2 (`W4-1`, `CRY-156`):**
`Y126_diag m` is symmetric (`Y^T = Y`), has `det = 0`, eigenvalues `(0, 0, m)`, and `rank = 1`
for all `m != 0`, whereas ANY nonzero `3 x 3` real skew-symmetric matrix (`A^T = -A`, `A != 0`)
has `0` diagonal and `finrank ker(A^T * A) = 1` (`rank = 2`, never `rank = 1`). -/
theorem Y126_diag_symm_rank1_vs_skew3_rank2 (m : ℝ) :
    (Y126_diag m)ᵀ = Y126_diag m ∧
    (Y126_diag m).det = 0 ∧
    Y126_diag m *ᵥ ![1, 0, 0] = 0 ∧
    Y126_diag m *ᵥ ![0, 1, 0] = 0 ∧
    Y126_diag m *ᵥ ![0, 0, 1] = m • ![0, 0, 1] ∧
    (m ≠ 0 → Module.finrank ℝ (LinearMap.range (Y126_diag m).mulVecLin) = 1) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A →
      (∀ i : Fin 3, A i i = 0) ∧ A.det = 0 ∧
      (A ≠ 0 → Module.finrank ℝ (LinearMap.range (Aᵀ * A).mulVecLin) = 2)) := by
  have hsym : (Y126_diag m)ᵀ = Y126_diag m := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y126_diag]
  have hdet : (Y126_diag m).det = 0 := by
    unfold Y126_diag
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  have hv0 : Y126_diag m *ᵥ ![1, 0, 0] = 0 := by
    ext i; fin_cases i <;> simp [Y126_diag, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv1 : Y126_diag m *ᵥ ![0, 1, 0] = 0 := by
    ext i; fin_cases i <;> simp [Y126_diag, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv2 : Y126_diag m *ᵥ ![0, 0, 1] = m • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [Y126_diag, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrk : m ≠ 0 → Module.finrank ℝ (LinearMap.range (Y126_diag m).mulVecLin) = 1 := by
    intro hm
    have hAx : ∀ x : Fin 3 → ℝ, Y126_diag m *ᵥ x = (m * x 2) • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
      intro x
      ext i
      fin_cases i <;> simp [Y126_diag, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hrange : LinearMap.range (Y126_diag m).mulVecLin =
        Submodule.span ℝ {(Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)} := by
      ext y
      rw [LinearMap.mem_range, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨m * x 2, by rw [Matrix.mulVecLin_apply]; exact (hAx x).symm⟩
      · rintro ⟨c, rfl⟩
        refine ⟨(c / m) • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ), ?_⟩
        rw [Matrix.mulVecLin_apply, hAx]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        rw [mul_div_cancel₀ c hm]
    have hne : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have h2 := congrFun h0 2
      simp at h2
    rw [hrange, finrank_span_singleton hne]
  have hskew : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A →
      (∀ i : Fin 3, A i i = 0) ∧ A.det = 0 ∧
      (A ≠ 0 → Module.finrank ℝ (LinearMap.range (Aᵀ * A).mulVecLin) = 2) := by
    intro A hA
    have hdiag : ∀ i : Fin 3, A i i = 0 := fun i => by
      have h := congrFun (congrFun hA i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have hAdet : A.det = 0 := by
      have hdet_eq : A.det = -A.det := by
        calc A.det = Aᵀ.det := (Matrix.det_transpose A).symm
          _ = (-A).det := by rw [hA]
          _ = (-1 : ℝ) ^ Fintype.card (Fin 3) * A.det := Matrix.det_neg A
          _ = -A.det := by simp; norm_num
      linarith
    refine ⟨hdiag, hAdet, fun hAne => ?_⟩
    have hM2_pos : 0 < A 1 2 ^ 2 + A 2 0 ^ 2 + A 0 1 ^ 2 := by
      by_contra hle
      have hle' : A 1 2 ^ 2 + A 2 0 ^ 2 + A 0 1 ^ 2 ≤ 0 := le_of_not_gt hle
      have ha12 : A 1 2 = 0 := by nlinarith [sq_nonneg (A 1 2), sq_nonneg (A 2 0), sq_nonneg (A 0 1)]
      have ha20 : A 2 0 = 0 := by nlinarith [sq_nonneg (A 1 2), sq_nonneg (A 2 0), sq_nonneg (A 0 1)]
      have ha01 : A 0 1 = 0 := by nlinarith [sq_nonneg (A 1 2), sq_nonneg (A 2 0), sq_nonneg (A 0 1)]
      have ha10 : A 1 0 = 0 := by
        have h := congrFun (congrFun hA 0) 1
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
      have ha02 : A 0 2 = 0 := by
        have h := congrFun (congrFun hA 2) 0
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
      have ha21 : A 2 1 = 0 := by
        have h := congrFun (congrFun hA 1) 2
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
      apply hAne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hdiag 0, hdiag 1, hdiag 2, ha01, ha02, ha10, ha12, ha20, ha21]
    have hspec := (skew3_spectral_and_koide A hA).2.2.2.2 hM2_pos
    have hker : Module.finrank ℝ (LinearMap.ker (Aᵀ * A).mulVecLin) = 1 := hspec.1
    have hrk_sum := LinearMap.finrank_range_add_finrank_ker (Aᵀ * A).mulVecLin
    rw [Module.finrank_fin_fun, hker] at hrk_sum
    omega
  exact ⟨hsym, hdet, hv0, hv1, hv2, hrk, hskew⟩

/-! ### §3B Exact `E_{10}` `epsTits10` `D_5` Descent and Relative Georgi-Jarlskog `-3` (`W4-1`) -/

/-- Upper-triangular `B_up10` pairing on `Z^10` (fast explicit form matching `cartanE 10`). -/
def B_up10 (a b : Fin 10 → ℤ) : ℤ :=
  (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 +
   a 5 * b 5 + a 6 * b 6 + a 7 * b 7 + a 8 * b 8 + a 9 * b 9) -
  (a 0 * b 2 + a 1 * b 3 + a 2 * b 3 + a 3 * b 4 + a 4 * b 5 +
   a 5 * b 6 + a 6 * b 7 + a 7 * b 8 + a 8 * b 9)

private def C10upperLit : Matrix (Fin 10) (Fin 10) ℤ :=
  !![ 0,  0, -1,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  0,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0, -1,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0, -1,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  0;
      0,  0,  0,  0,  0,  0,  0,  0,  0, -1;
      0,  0,  0,  0,  0,  0,  0,  0,  0,  0]

private def c10UpperBool : Bool :=
  (List.finRange 10).all fun i =>
    (List.finRange 10).all fun j =>
      (if i < j then C10lit i j else 0) == C10upperLit i j

private lemma c10UpperBool_true : c10UpperBool = true := by
  decide +kernel

private lemma C10lit_upper_chk :
    ∀ i j : Fin 10, (if i < j then C10lit i j else 0) = C10upperLit i j := by
  intro i j
  have h := c10UpperBool_true
  unfold c10UpperBool at h
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

private lemma B_up10_eq_cartanE (a b : Fin 10 → ℤ) :
    B_up10 a b = (∑ i : Fin 10, a i * b i) +
      ∑ i : Fin 10, ∑ j : Fin 10, if i < j then a i * cartanE 10 i j * b j else 0 := by
  rw [← C10lit_eq_cartanE10]
  have hterm : ∀ i j : Fin 10,
      (if i < j then a i * C10lit i j * b j else 0) = a i * C10upperLit i j * b j := by
    intro i j
    have h := C10lit_upper_chk i j
    split_ifs at h ⊢
    · rw [h]
    · rw [← h, mul_zero, zero_mul]
  simp_rw [hterm, fin10_sum_eq, C10upperLit]
  simp [B_up10]
  ring

/-- Triangular-number sum `g_tri10(a) = sum_i a_i (a_i + 1) / 2` on `Z^10`. -/
def g_tri10 (a : Fin 10 → ℤ) : ℤ :=
  TitsShift.tri (a 0) + TitsShift.tri (a 1) + TitsShift.tri (a 2) + TitsShift.tri (a 3) +
  TitsShift.tri (a 4) + TitsShift.tri (a 5) + TitsShift.tri (a 6) + TitsShift.tri (a 7) +
  TitsShift.tri (a 8) + TitsShift.tri (a 9)

private lemma g_tri10_eq_sum (a : Fin 10 → ℤ) :
    g_tri10 a = ∑ i : Fin 10, TitsShift.tri (a i) :=
  (fin10_sum_eq fun i => TitsShift.tri (a i)).symm

/-- Exact `E_{10}` Tits cocycle `eps_tits10(a, b) = (-1)^{B_up10(a, b) + g_tri10(a) + g_tri10(b) + g_tri10(a+b)}`. -/
def epsTits10 (a b : Fin 10 → ℤ) : ℤ :=
  if (B_up10 a b + g_tri10 a + g_tri10 b + g_tri10 (a + b)) % 2 = 0 then 1 else -1

/-- Helper: `i`-th root of `copy1/2/3` (`copyListOf k`). -/
def copyVec16 (k : Fin 3) (i : Fin 16) : Fin 8 → ℤ :=
  (copyListOf k).getD i.val 0

/-- Sparse `16 x 16` matrix of `ad_{f_m}` (`neg = true`) or `ad_{e_m}` (`neg = false`) acting on
slot `1` (`V_{16}(1, 0)`) or slot `2` (`V_{16}(0, 3)`) in the `E_{10}` Tits basis. -/
def opSlot16L (k : Fin 3) (L f : ℤ) (m : Fin 5) (neg : Bool) : Mat16L :=
  let em : Fin 10 → ℤ := if neg then -(eVec 10 ⟨m.val, by omega⟩) else eVec 10 ⟨m.val, by omega⟩
  let em8 : Fin 8 → ℤ := fun t => em ⟨t.val, by omega⟩
  (List.finRange 16).map fun ip =>
    (List.finRange 16).map fun i =>
      let rp := copyVec16 k ip
      let ri := copyVec16 k i
      if ri - em8 = rp then epsTits10 em (makeV10 (-ri) L f) else 0

/-- `ad_{e_m}` / `ad_{f_m}` action on `V_{16}(1, 0) x V_{16}(0, 3)` (`Mat16L` cached form). -/
def actD5_16L (k : Fin 3) (m : Fin 5) (neg : Bool) (M : Mat16L) : Mat16L :=
  matAdd16L
    (Weil16.matMulL (opSlot16L k 1 0 m neg) M)
    (Weil16.matMulL M (Weil16.matTransL (opSlot16L k 0 3 m neg)))

/-- Apply a list of `D_5` lowering operators `f_{m}` to a `16 x 16` matrix `M : Mat16L`. -/
def applyD5Word16L (k : Fin 3) (w : List (Fin 5)) (M : Mat16L) : Mat16L :=
  w.foldl (fun acc m => actD5_16L k m true acc) M

/-- Highest-weight state `|(nu^c_k)@(1,0)> x |(nu^c_k)@(0,3)>` as `Mat16L`. -/
def hwNuC16L (k : Fin 3) : Mat16L :=
  (List.finRange 16).map fun i =>
    (List.finRange 16).map fun j =>
      if copyVec16 k i = nuCOf k ∧ copyVec16 k j = nuCOf k then 1 else 0

/-- Unique `SU(3)_c`-singlet `H_u^{(126bar)}` state in `V_{16}(1, 0) x V_{16}(0, 3)` obtained by
`D_5` lowering from `-(2 * nu^c_k)` (`words_Hu` with exact weights `[-3, 2, -1]`). -/
def Hu_126_16L (k : Fin 3) : Mat16L :=
  let hw := hwNuC16L k
  let t1 := matScale16L (-3) (applyD5Word16L k [4, 3, 1, 2, 0, 3, 2, 4, 3, 1] hw)
  let t2 := matScale16L 2 (applyD5Word16L k [4, 3, 1, 2, 0, 3, 4, 3, 1, 2] hw)
  let t3 := matScale16L (-1) (applyD5Word16L k [4, 3, 1, 2, 0, 4, 3, 1, 2, 3] hw)
  matAdd16L (matAdd16L t1 t2) t3

/-- Unique `SU(3)_c`-singlet `H_d^{(126bar)}` state in `V_{16}(1, 0) x V_{16}(0, 3)` obtained by
`D_5` lowering from `-(2 * nu^c_k)` (`words_Hd` with exact weights `[-3, 2, -1]`). -/
def Hd_126_16L (k : Fin 3) : Mat16L :=
  let hw := hwNuC16L k
  let t1 := matScale16L (-3) (applyD5Word16L k [4, 3, 1, 2, 0, 3, 2, 4, 3, 4] hw)
  let t2 := matScale16L 2 (applyD5Word16L k [4, 3, 1, 2, 0, 3, 4, 3, 2, 4] hw)
  let t3 := matScale16L (-1) (applyD5Word16L k [4, 3, 1, 2, 3, 4, 3, 2, 0, 4] hw)
  matAdd16L (matAdd16L t1 t2) t3

/-- `(10, 10)` real Higgs roots `v_{Hu}(k)` and `v_{Hd}(k)` at `(L, f) = (1, 1)` for `copy1..3`. -/
def vHu10_11 : Fin 3 → (Fin 10 → ℤ)
  | 0 => ![3, 4, 6, 9, 8, 6, 6, 4, 2, 1]
  | 1 => ![3, 4, 6, 9, 8, 6, 4, 4, 2, 1]
  | 2 => ![3, 4, 6, 9, 8, 6, 4, 2, 2, 1]

def vHd10_11 : Fin 3 → (Fin 10 → ℤ)
  | 0 => ![3, 5, 6, 9, 7, 6, 6, 4, 2, 1]
  | 1 => ![3, 5, 6, 9, 7, 6, 4, 4, 2, 1]
  | 2 => ![3, 5, 6, 9, 7, 6, 4, 2, 2, 1]

private def steps_vHu0_11 : List (Fin 10) :=
  [4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0,
   8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]

private def steps_vHd0_11 : List (Fin 10) :=
  [1, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0,
   8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]

private lemma vHu0_11_desc_check :
    steps_vHu0_11.foldl (fun l k => reflL (cartanE 10) k l) [3, 4, 6, 9, 8, 6, 6, 4, 2, 1] =
      unitL 10 9 := by
  decide +kernel

private lemma vHd0_11_desc_check :
    steps_vHd0_11.foldl (fun l k => reflL (cartanE 10) k l) [3, 5, 6, 9, 7, 6, 6, 4, 2, 1] =
      unitL 10 9 := by
  decide +kernel

private lemma v10_11_props_chk :
    vHu10_11 1 = sE 10 6 (vHu10_11 0) ∧
    vHu10_11 2 = sE 10 7 (vHu10_11 1) ∧
    vHd10_11 1 = sE 10 6 (vHd10_11 0) ∧
    vHd10_11 2 = sE 10 7 (vHd10_11 1) ∧
    (∀ k : Fin 3, nrmE 10 (vHu10_11 k) = 2 ∧ nrmE 10 (vHd10_11 k) = 2 ∧
      d5Labels10 (vHu10_11 k) = ![0, -1, 0, 0, 1] ∧
      d5Labels10 (vHd10_11 k) = ![0, 1, 0, 0, -1]) := by
  decide +kernel

def GJ126_Prop : Prop :=
  ∀ k : Fin 3,
    let Hu := Hu_126_16L k
    let Hd := Hd_126_16L k
    toMat16 Hu = (toMat16 Hu)ᵀ ∧ toMat16 Hd = (toMat16 Hd)ᵀ ∧
    toMat16 (actD5_16L k 0 true Hu) = 0 ∧ toMat16 (actD5_16L k 0 false Hu) = 0 ∧
    toMat16 (actD5_16L k 2 true Hu) = 0 ∧ toMat16 (actD5_16L k 2 false Hu) = 0 ∧
    toMat16 (actD5_16L k 0 true Hd) = 0 ∧ toMat16 (actD5_16L k 0 false Hd) = 0 ∧
    toMat16 (actD5_16L k 2 true Hd) = 0 ∧ toMat16 (actD5_16L k 2 false Hd) = 0 ∧
    ∀ i j : Fin 16,
      let r1 := copyVec16 k i
      let r2 := copyVec16 k j
      (isSpecies 4 r1 = true → isSpecies 5 r2 = true → c1 r1 + c1 r2 = 0 ∧ c2 r1 + c2 r2 = 0 →
        toMat16 Hu i j * colFix r1 = 1) ∧
      (isSpecies 0 r1 = true → isSpecies 1 r2 = true → toMat16 Hu i j = 3) ∧
      (isSpecies 6 r1 = true → isSpecies 7 r2 = true → c1 r1 + c1 r2 = 0 ∧ c2 r1 + c2 r2 = 0 →
        toMat16 Hd i j * colFix r1 = 1) ∧
      (isSpecies 2 r1 = true → isSpecies 3 r2 = true → toMat16 Hd i j = 3)

/-- `(10, 10)` Yukawa specification at `(1, 1)`. Note that `makeV10 (-(r1 + r2)) 1 1 = vHu10_11 k`
corresponds to constituent roots `makeV10 (-r1) 1 0` and `makeV10 (-r2) 0 1`, while `epsTits10`
evaluates identically on `(makeV10 r1 1 0, makeV10 r2 0 1)` across all pairs in `copy1..3`. -/
def GJ10_Prop : Prop :=
  ∀ k : Fin 3,
    let sgn : ℤ := if k = 1 then -1 else 1
    ∀ r1 ∈ copyListOf k, ∀ r2 ∈ copyListOf k,
      (makeV10 (-(r1 + r2)) 1 1 = vHu10_11 k →
        (isSpecies 4 r1 = true → isSpecies 5 r2 = true →
          epsTits10 (makeV10 r1 1 0) (makeV10 r2 0 1) * colFix r1 = sgn) ∧
        (isSpecies 0 r1 = true → isSpecies 1 r2 = true →
          epsTits10 (makeV10 r1 1 0) (makeV10 r2 0 1) = -sgn)) ∧
      (makeV10 (-(r1 + r2)) 1 1 = vHd10_11 k →
        (isSpecies 6 r1 = true → isSpecies 7 r2 = true →
          epsTits10 (makeV10 r1 1 0) (makeV10 r2 0 1) * colFix r1 = -sgn) ∧
        (isSpecies 2 r1 = true → isSpecies 3 r2 = true →
          epsTits10 (makeV10 r1 1 0) (makeV10 r2 0 1) = sgn))

private def sparse16L (entries : List (ℕ × ℕ × ℤ)) : Mat16L :=
  (List.finRange 16).map fun i =>
    (List.finRange 16).map fun j =>
      entries.foldl (fun acc p => if p.1 = i.val ∧ p.2.1 = j.val then acc + p.2.2 else acc) 0

private def opSlotLit16L : Fin 5 → Mat16L
  | 0 => sparse16L [(6, 3, -1), (8, 5, -1), (10, 7, -1), (11, 9, -1)]
  | 1 => sparse16L [(4, 2, -1), (5, 3, -1), (8, 6, -1), (15, 14, -1)]
  | 2 => sparse16L [(3, 2, -1), (5, 4, -1), (12, 10, 1), (13, 11, 1)]
  | 3 => sparse16L [(2, 1, 1), (7, 5, 1), (10, 8, 1), (14, 13, -1)]
  | 4 => sparse16L [(1, 0, -1), (9, 7, -1), (11, 10, -1), (13, 12, -1)]

private def hwNuC_lit16L : Mat16L := sparse16L [(0, 0, 1)]

private def Hu126_lit : Mat16L :=
  sparse16L [(0, 15, 3), (4, 12, -1), (5, 10, -1), (7, 8, 1),
    (8, 7, 1), (10, 5, -1), (12, 4, -1), (15, 0, 3)]

private def Hd126_lit : Mat16L :=
  sparse16L [(1, 14, 3), (2, 13, -1), (3, 11, -1), (6, 9, 1),
    (9, 6, 1), (11, 3, -1), (13, 2, -1), (14, 1, 3)]

private lemma opSlot16L_10_true_eq (k : Fin 3) (m : Fin 5) :
    opSlot16L k 1 0 m true = opSlotLit16L m := by
  fin_cases k <;> fin_cases m <;> decide +kernel

private lemma opSlot16L_03_true_eq (k : Fin 3) (m : Fin 5) :
    opSlot16L k 0 3 m true = opSlotLit16L m := by
  fin_cases k <;> fin_cases m <;> decide +kernel

private lemma hwNuC16L_eq_lit (k : Fin 3) :
    hwNuC16L k = hwNuC_lit16L := by
  fin_cases k <;> decide +kernel

private def actD5_lit16L (m : Fin 5) (M : Mat16L) : Mat16L :=
  matAdd16L
    (Weil16.matMulL (opSlotLit16L m) M)
    (Weil16.matMulL M (Weil16.matTransL (opSlotLit16L m)))

private def applyD5Word_lit16L (w : List (Fin 5)) (M : Mat16L) : Mat16L :=
  w.foldl (fun acc m => actD5_lit16L m acc) M

private lemma actD5_16L_true_eq_lit (k : Fin 3) (m : Fin 5) (M : Mat16L) :
    actD5_16L k m true M = actD5_lit16L m M := by
  simp only [actD5_16L, actD5_lit16L, opSlot16L_10_true_eq, opSlot16L_03_true_eq]

private lemma applyD5Word16L_eq_lit (k : Fin 3) (w : List (Fin 5)) (M : Mat16L) :
    applyD5Word16L k w M = applyD5Word_lit16L w M := by
  induction w generalizing M with
  | nil => rfl
  | cons m ws ih =>
    simp only [applyD5Word16L, applyD5Word_lit16L, List.foldl_cons] at ih ⊢
    rw [actD5_16L_true_eq_lit]
    exact ih _

private def Hu_from_lit : Mat16L :=
  let t1 := matScale16L (-3) (applyD5Word_lit16L [4, 3, 1, 2, 0, 3, 2, 4, 3, 1] hwNuC_lit16L)
  let t2 := matScale16L 2 (applyD5Word_lit16L [4, 3, 1, 2, 0, 3, 4, 3, 1, 2] hwNuC_lit16L)
  let t3 := matScale16L (-1) (applyD5Word_lit16L [4, 3, 1, 2, 0, 4, 3, 1, 2, 3] hwNuC_lit16L)
  matAdd16L (matAdd16L t1 t2) t3

private def Hd_from_lit : Mat16L :=
  let t1 := matScale16L (-3) (applyD5Word_lit16L [4, 3, 1, 2, 0, 3, 2, 4, 3, 4] hwNuC_lit16L)
  let t2 := matScale16L 2 (applyD5Word_lit16L [4, 3, 1, 2, 0, 3, 4, 3, 2, 4] hwNuC_lit16L)
  let t3 := matScale16L (-1) (applyD5Word_lit16L [4, 3, 1, 2, 3, 4, 3, 2, 0, 4] hwNuC_lit16L)
  matAdd16L (matAdd16L t1 t2) t3

private lemma HuHd_from_lit_eq :
    Hu_from_lit = Hu126_lit ∧ Hd_from_lit = Hd126_lit := by
  decide +kernel

private lemma HuHd_126_16L_eq_lit (k : Fin 3) :
    Hu_126_16L k = Hu126_lit ∧ Hd_126_16L k = Hd126_lit := by
  refine ⟨?_, ?_⟩
  · unfold Hu_126_16L
    simp only [hwNuC16L_eq_lit, applyD5Word16L_eq_lit]
    exact HuHd_from_lit_eq.1
  · unfold Hd_126_16L
    simp only [hwNuC16L_eq_lit, applyD5Word16L_eq_lit]
    exact HuHd_from_lit_eq.2

private lemma mat16L_lit_symm_chk :
    Weil16.matTransL Hu126_lit = Hu126_lit ∧
    Weil16.matTransL Hd126_lit = Hd126_lit := by
  decide +kernel

private lemma mat16L_lit_singlet_chk (k : Fin 3) :
    actD5_16L k 0 true Hu126_lit = zero16L ∧
    actD5_16L k 0 false Hu126_lit = zero16L ∧
    actD5_16L k 2 true Hu126_lit = zero16L ∧
    actD5_16L k 2 false Hu126_lit = zero16L ∧
    actD5_16L k 0 true Hd126_lit = zero16L ∧
    actD5_16L k 0 false Hd126_lit = zero16L ∧
    actD5_16L k 2 true Hd126_lit = zero16L ∧
    actD5_16L k 2 false Hd126_lit = zero16L := by
  fin_cases k <;> decide +kernel

private def mat16L_lit_GJ_entries_bool : Bool :=
  (List.finRange 3).all fun k =>
    (List.finRange 16).all fun i =>
      (List.finRange 16).all fun j =>
        ((!(isSpecies 4 (copyVec16 k i) && isSpecies 5 (copyVec16 k j) &&
            (c1 (copyVec16 k i) + c1 (copyVec16 k j) == 0) &&
            (c2 (copyVec16 k i) + c2 (copyVec16 k j) == 0))) ||
          (toMat16 Hu126_lit i j * colFix (copyVec16 k i) == 1)) &&
        ((!(isSpecies 0 (copyVec16 k i) && isSpecies 1 (copyVec16 k j))) ||
          (toMat16 Hu126_lit i j == 3)) &&
        ((!(isSpecies 6 (copyVec16 k i) && isSpecies 7 (copyVec16 k j) &&
            (c1 (copyVec16 k i) + c1 (copyVec16 k j) == 0) &&
            (c2 (copyVec16 k i) + c2 (copyVec16 k j) == 0))) ||
          (toMat16 Hd126_lit i j * colFix (copyVec16 k i) == 1)) &&
        ((!(isSpecies 2 (copyVec16 k i) && isSpecies 3 (copyVec16 k j))) ||
          (toMat16 Hd126_lit i j == 3))

private lemma mat16L_lit_GJ_entries_bool_true : mat16L_lit_GJ_entries_bool = true := by
  decide +kernel

private lemma mat16L_lit_GJ_entries_chk :
    ∀ k : Fin 3, ∀ i j : Fin 16,
      (isSpecies 4 (copyVec16 k i) = true → isSpecies 5 (copyVec16 k j) = true →
        c1 (copyVec16 k i) + c1 (copyVec16 k j) = 0 ∧
        c2 (copyVec16 k i) + c2 (copyVec16 k j) = 0 →
        toMat16 Hu126_lit i j * colFix (copyVec16 k i) = 1) ∧
      (isSpecies 0 (copyVec16 k i) = true → isSpecies 1 (copyVec16 k j) = true →
        toMat16 Hu126_lit i j = 3) ∧
      (isSpecies 6 (copyVec16 k i) = true → isSpecies 7 (copyVec16 k j) = true →
        c1 (copyVec16 k i) + c1 (copyVec16 k j) = 0 ∧
        c2 (copyVec16 k i) + c2 (copyVec16 k j) = 0 →
        toMat16 Hd126_lit i j * colFix (copyVec16 k i) = 1) ∧
      (isSpecies 2 (copyVec16 k i) = true → isSpecies 3 (copyVec16 k j) = true →
        toMat16 Hd126_lit i j = 3) := by
  intro k i j
  have h := mat16L_lit_GJ_entries_bool_true
  unfold mat16L_lit_GJ_entries_bool at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h k (List.mem_finRange k) i (List.mem_finRange i) j (List.mem_finRange j) with
    ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs4 hs5 ⟨hc1, hc2⟩
    rcases h1 with hneg | hok
    · simp [hs4, hs5, hc1, hc2] at hneg
    · exact hok
  · intro hs0 hs1
    rcases h2 with hneg | hok
    · simp [hs0, hs1] at hneg
    · exact hok
  · intro hs6 hs7 ⟨hc1, hc2⟩
    rcases h3 with hneg | hok
    · simp [hs6, hs7, hc1, hc2] at hneg
    · exact hok
  · intro hs2 hs3
    rcases h4 with hneg | hok
    · simp [hs2, hs3] at hneg
    · exact hok

private def zero16L_entries_bool : Bool :=
  (List.finRange 16).all fun a =>
    (List.finRange 16).all fun b =>
      toMat16 zero16L a b == 0

private lemma zero16L_entries_bool_true : zero16L_entries_bool = true := by
  decide +kernel

private lemma toMat16_zero16L : toMat16 zero16L = 0 := by
  ext i j
  have h := zero16L_entries_bool_true
  unfold zero16L_entries_bool at h
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

private lemma mat16L_126_GJ_all : GJ126_Prop := by
  intro k
  dsimp only
  obtain ⟨hHu, hHd⟩ := HuHd_126_16L_eq_lit k
  rw [hHu, hHd]
  have hsymHu : toMat16 Hu126_lit = (toMat16 Hu126_lit)ᵀ := by
    rw [← Weil16.toMat16_trans, mat16L_lit_symm_chk.1]
  have hsymHd : toMat16 Hd126_lit = (toMat16 Hd126_lit)ᵀ := by
    rw [← Weil16.toMat16_trans, mat16L_lit_symm_chk.2]
  have hs := mat16L_lit_singlet_chk k
  refine ⟨hsymHu, hsymHd,
    by rw [hs.1, toMat16_zero16L], by rw [hs.2.1, toMat16_zero16L],
    by rw [hs.2.2.1, toMat16_zero16L], by rw [hs.2.2.2.1, toMat16_zero16L],
    by rw [hs.2.2.2.2.1, toMat16_zero16L], by rw [hs.2.2.2.2.2.1, toMat16_zero16L],
    by rw [hs.2.2.2.2.2.2.1, toMat16_zero16L], by rw [hs.2.2.2.2.2.2.2, toMat16_zero16L],
    fun i j => mat16L_lit_GJ_entries_chk k i j⟩

private lemma mat_10_GJ_chk : GJ10_Prop := by
  unfold GJ10_Prop
  decide +kernel

private lemma copyList3_BL_eigenvalues_chk :
    ∀ r ∈ copyList3,
      ((isSpecies 4 r = true ∨ isSpecies 6 r = true) → hml3 r = 1) ∧
      ((isSpecies 5 r = true ∨ isSpecies 7 r = true) → hml3 r = -1) ∧
      ((isSpecies 0 r = true ∨ isSpecies 2 r = true) → hml3 r = -3) ∧
      ((isSpecies 1 r = true ∨ isSpecies 3 r = true) → hml3 r = 3) := by
  decide +kernel

/-- **Exact Relative Georgi-Jarlskog `-3` Factor from `E_{10}` `epsTits10` Descent & `(B - L)` (`W4-1`):**
1. Across all `3` copies `copy1..3`, descending from `-(2 * nu^c_k)` in `V_{16}(1,0) x V_{16}(0,3)`
   isolates symmetric `SU(3)_c`-singlets `Hu_126_16L k` and `Hd_126_16L k` with `Y_u = +1, Y_nu = +3`
   and `Y_d = +1, Y_e = +3` across all `3` colors (`(Y_e / Y_d)_{126bar} = (Y_nu / Y_u)_{126bar} = +3`).
2. In the exact same `epsTits10` and `colFix` basis, `(10, 10)` real Higgs roots `vHu10_11 k` and
   `vHd10_11 k` (`IsRoot (cartanE 10)`, `nrmE 10 = 2`) yield `(Y_e / Y_d)_{10} = (Y_nu / Y_u)_{10} = -1`
   across all `3` copies, giving the exact relative Georgi-Jarlskog factor `(+3) / (-1) = -3`.
3. Matches exact `(B - L) = hml3 / 3` eigenvalues across all `48` roots `copyList3`
   (`Q: +1/3, u^c/d^c: -1/3, L: -1, nu^c/e^c: +1`, ratio `(-1) / (+1/3) = -3`). -/
theorem E10_126bar_relative_GeorgiJarlskog_minusThree :
    (∀ k : Fin 3,
      IsRoot (cartanE 10) (vHu10_11 k) ∧ IsRoot (cartanE 10) (vHd10_11 k) ∧
      nrmE 10 (vHu10_11 k) = 2 ∧ nrmE 10 (vHd10_11 k) = 2) ∧
    GJ126_Prop ∧
    GJ10_Prop ∧
    ((3 : ℚ) / (-1 : ℚ) = -3) ∧
    (∀ r ∈ copyList3,
      ((isSpecies 4 r = true ∨ isSpecies 6 r = true) → (hml3 r : ℚ) / 3 = 1 / 3) ∧
      ((isSpecies 5 r = true ∨ isSpecies 7 r = true) → (hml3 r : ℚ) / 3 = -(1 / 3)) ∧
      ((isSpecies 0 r = true ∨ isSpecies 2 r = true) → (hml3 r : ℚ) / 3 = -1) ∧
      ((isSpecies 1 r = true ∨ isSpecies 3 r = true) → (hml3 r : ℚ) / 3 = 1)) := by
  have hu0 : IsRoot (cartanE 10) (vHu10_11 0) :=
    (isRoot_of_reflL_descent_loc 10 (vHu10_11 0) [3, 4, 6, 9, 8, 6, 6, 4, 2, 1]
      (by decide) steps_vHu0_11 9 vHu0_11_desc_check).1
  have hu1 : IsRoot (cartanE 10) (vHu10_11 1) := by
    rw [v10_11_props_chk.1, sE_eq_refl]; exact IsRoot.refl 6 hu0
  have hu2 : IsRoot (cartanE 10) (vHu10_11 2) := by
    rw [v10_11_props_chk.2.1, sE_eq_refl]; exact IsRoot.refl 7 hu1
  have hd0 : IsRoot (cartanE 10) (vHd10_11 0) :=
    (isRoot_of_reflL_descent_loc 10 (vHd10_11 0) [3, 5, 6, 9, 7, 6, 6, 4, 2, 1]
      (by decide) steps_vHd0_11 9 vHd0_11_desc_check).1
  have hd1 : IsRoot (cartanE 10) (vHd10_11 1) := by
    rw [v10_11_props_chk.2.2.1, sE_eq_refl]; exact IsRoot.refl 6 hd0
  have hd2 : IsRoot (cartanE 10) (vHd10_11 2) := by
    rw [v10_11_props_chk.2.2.2.1, sE_eq_refl]; exact IsRoot.refl 7 hd1
  refine ⟨fun k => ?_, mat16L_126_GJ_all, mat_10_GJ_chk, by norm_num, fun r hr => ?_⟩
  · have hn := v10_11_props_chk.2.2.2.2 k
    fin_cases k
    · exact ⟨hu0, hd0, hn.1, hn.2.1⟩
    · exact ⟨hu1, hd1, hn.1, hn.2.1⟩
    · exact ⟨hu2, hd2, hn.1, hn.2.1⟩
  · obtain ⟨hQ, huc, hL, hnuc⟩ := copyList3_BL_eigenvalues_chk r hr
    refine ⟨fun h => by rw [hQ h]; norm_num, fun h => by rw [huc h]; norm_num,
      fun h => by rw [hL h]; norm_num, fun h => by rw [hnuc h]; norm_num⟩

/-! ### §3C Exact Seesaw Separation Algebraic Toy Theorem (`W4-1` §4) -/

/-- Hierarchical Dirac Yukawa matrix `Y_f(eps) = diag(c1 eps^2, c2 eps, c3)`. -/
def Yf_toy (c1 c2 c3 eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![c1 * eps ^ 2, c2 * eps, c3]

/-- Steep quadratic right-handed Majorana matrix `M_R(eps) = diag(d1 eps^4, d2 eps^2, d3)`. -/
def MR_steep (d1 d2 d3 eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![d1 * eps ^ 4, d2 * eps ^ 2, d3]

/-- Exact inverse of `MR_steep`. -/
noncomputable def MR_steep_inv (d1 d2 d3 eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(d1 * eps ^ 4)⁻¹, (d2 * eps ^ 2)⁻¹, d3⁻¹]

/-- Flat (non-hierarchical) Majorana matrix `M_R = diag(d1, d2, d3)` and its inverse. -/
def MR_flat (d1 d2 d3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![d1, d2, d3]

noncomputable def MR_flat_inv (d1 d2 d3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![d1⁻¹, d2⁻¹, d3⁻¹]

/-- **Seesaw Separation Algebraic Toy Theorem (`W4-1` §4):**
For symmetric `Y_f(eps) = diag(c1 eps^2, c2 eps, c3)` (`c_i, d_i, eps != 0`):
1. With steeper quadratic `M_R(eps) = diag(d1 eps^4, d2 eps^2, d3)`, the seesaw matrix
   `-(Y_f(eps) * M_R(eps)^{-1} * Y_f(eps)^T) = diag(-c1^2/d1, -c2^2/d2, -c3^2/d3)` is STRICTLY
   `eps`-independent (`O(1)` across all three generations even as `eps -> 0`).
2. With flat `M_R = diag(d1, d2, d3)`, `-(Y_f(eps) * M_R^{-1} * Y_f(eps)^T)` remains strictly
   hierarchical `(O(eps^4), O(eps^2), O(1))`.
3. General `3 x 3` seesaw congruence: if `Y = D_L * Y_0 * D_R` and `D_R * M_R^{-1} * D_R^T = M_0^{-1}`
   (when `M_R ~ D_R M_0 D_R`), `D_R` cancels ONLY on one side leaving `-(D_L * (Y_0 * M_0^{-1} * Y_0^T) * D_L^T)`. -/
theorem seesaw_separation_algebraic_theorem (c1 c2 c3 d1 d2 d3 eps : ℝ)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (heps : eps ≠ 0) :
    MR_steep d1 d2 d3 eps * MR_steep_inv d1 d2 d3 eps = 1 ∧
    MR_flat d1 d2 d3 * MR_flat_inv d1 d2 d3 = 1 ∧
    -(Yf_toy c1 c2 c3 eps * MR_steep_inv d1 d2 d3 eps * (Yf_toy c1 c2 c3 eps)ᵀ) =
      Matrix.diagonal ![-(c1 ^ 2 / d1), -(c2 ^ 2 / d2), -(c3 ^ 2 / d3)] ∧
    -(Yf_toy c1 c2 c3 eps * MR_flat_inv d1 d2 d3 * (Yf_toy c1 c2 c3 eps)ᵀ) =
      Matrix.diagonal ![-(c1 ^ 2 / d1) * eps ^ 4, -(c2 ^ 2 / d2) * eps ^ 2, -(c3 ^ 2 / d3)] ∧
    (∀ (DL DR Y0 MRinv M0inv : Matrix (Fin 3) (Fin 3) ℝ),
      DR * MRinv * DRᵀ = M0inv →
      -((DL * Y0 * DR) * MRinv * (DL * Y0 * DR)ᵀ) =
        -(DL * (Y0 * M0inv * Y0ᵀ) * DLᵀ)) := by
  have hinv_steep : MR_steep d1 d2 d3 eps * MR_steep_inv d1 d2 d3 eps = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MR_steep, MR_steep_inv]
    all_goals field_simp [hd1, hd2, hd3, heps]
  have hinv_flat : MR_flat d1 d2 d3 * MR_flat_inv d1 d2 d3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MR_flat, MR_flat_inv]
    all_goals field_simp [hd1, hd2, hd3]
  have hseesaw_steep :
      -(Yf_toy c1 c2 c3 eps * MR_steep_inv d1 d2 d3 eps * (Yf_toy c1 c2 c3 eps)ᵀ) =
        Matrix.diagonal ![-(c1 ^ 2 / d1), -(c2 ^ 2 / d2), -(c3 ^ 2 / d3)] := by
    have htr : (Yf_toy c1 c2 c3 eps)ᵀ = Yf_toy c1 c2 c3 eps := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Yf_toy]
    rw [htr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Yf_toy, MR_steep_inv]
    all_goals field_simp [hd1, hd2, hd3, heps]
  have hseesaw_flat :
      -(Yf_toy c1 c2 c3 eps * MR_flat_inv d1 d2 d3 * (Yf_toy c1 c2 c3 eps)ᵀ) =
        Matrix.diagonal ![-(c1 ^ 2 / d1) * eps ^ 4, -(c2 ^ 2 / d2) * eps ^ 2, -(c3 ^ 2 / d3)] := by
    have htr : (Yf_toy c1 c2 c3 eps)ᵀ = Yf_toy c1 c2 c3 eps := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Yf_toy]
    rw [htr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Yf_toy, MR_flat_inv]
    all_goals field_simp [hd1, hd2, hd3]
  refine ⟨hinv_steep, hinv_flat, hseesaw_steep, hseesaw_flat, fun DL DR Y0 MRinv M0inv hDR => ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc -((DL * Y0 * DR) * MRinv * (DRᵀ * (Y0ᵀ * DLᵀ)))
      = -(DL * (Y0 * (DR * MRinv * DRᵀ) * Y0ᵀ) * DLᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = -(DL * (Y0 * M0inv * Y0ᵀ) * DLᵀ) := by rw [hDR]

/-- **Section 3 Theorem (`E10_Symmetric126_Rank1_GeorgiJarlskogMinus3_And_SeesawSeparation`):**
1. Diagonal `nu^c_i nu^c_i` `E_{10}` real roots at `(L, f) = (1, 3)` (`nrmE 10 = 2`, `126bar`),
   contrasted with `H_u/H_d` dropping by `4` to `nrmE 10 = -2`.
2. Symmetric rank-1 `(0, 0, m)` lift (`Y126_diag`) vs skew rank-2 no-go.
3. Exact relative Georgi-Jarlskog `-3` factor from `E_{10}` `epsTits10` descent (`+3 / (-1) = -3`)
   and `(B - L)` eigenvalues across `copyList3`.
4. Exact seesaw separation algebraic theorem (`M_R ~ (eps^4, eps^2, 1)` gives `eps`-independent `O(1)`
   `m_nu`, while flat `M_R` preserves `(eps^4, eps^2, 1)`). -/
theorem E10_Symmetric126_Rank1_GeorgiJarlskogMinus3_And_SeesawSeparation :
    ((∀ i : Fin 3,
      nuCOf i ∈ copyListOf i ∧
      (∀ r ∈ copyListOf i, isSpecies 1 r = true ↔ r = nuCOf i) ∧
      IsRoot (cartanE 10) (nuCDiag13 i) ∧
      nrmE 10 (nuCDiag13 i) = 2 ∧
      nuCDiag13 i 9 = 1 ∧ nuCDiag13 i 8 - nuCDiag13 i 9 = 3 ∧
      d5Labels10 (nuCDiag13 i) = ![0, 0, 0, 0, 2]) ∧
     a3FamLabels10 (nuCDiag13 0) = ![2, 0, 0] ∧
     a3FamLabels10 (nuCDiag13 1) = ![-2, 2, 0] ∧
     a3FamLabels10 (nuCDiag13 2) = ![0, -2, 2] ∧
     (d5Norm4_E10 ![0, 0, 0, 0, 2] - d5Norm4_E10 ![0, -1, 0, 0, 1] = 16 ∧
      nrmE 10 hu126Diag13 = -2)) ∧
    (∀ m : ℝ,
      (Y126_diag m)ᵀ = Y126_diag m ∧ (Y126_diag m).det = 0 ∧
      (m ≠ 0 → Module.finrank ℝ (LinearMap.range (Y126_diag m).mulVecLin) = 1) ∧
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A →
        (∀ i : Fin 3, A i i = 0) ∧ A.det = 0 ∧
        (A ≠ 0 → Module.finrank ℝ (LinearMap.range (Aᵀ * A).mulVecLin) = 2)) ∧
    ((∀ k : Fin 3,
      IsRoot (cartanE 10) (vHu10_11 k) ∧ IsRoot (cartanE 10) (vHd10_11 k) ∧
      nrmE 10 (vHu10_11 k) = 2 ∧ nrmE 10 (vHd10_11 k) = 2) ∧
     GJ126_Prop ∧
     GJ10_Prop ∧
     ((3 : ℚ) / (-1 : ℚ) = -3) ∧
     (∀ r ∈ copyList3,
      ((isSpecies 4 r = true ∨ isSpecies 6 r = true) → (hml3 r : ℚ) / 3 = 1 / 3) ∧
      ((isSpecies 5 r = true ∨ isSpecies 7 r = true) → (hml3 r : ℚ) / 3 = -(1 / 3)) ∧
      ((isSpecies 0 r = true ∨ isSpecies 2 r = true) → (hml3 r : ℚ) / 3 = -1) ∧
      ((isSpecies 1 r = true ∨ isSpecies 3 r = true) → (hml3 r : ℚ) / 3 = 1))) ∧
    (∀ c1 c2 c3 d1 d2 d3 eps : ℝ, d1 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 → eps ≠ 0 →
      MR_steep d1 d2 d3 eps * MR_steep_inv d1 d2 d3 eps = 1 ∧
      -(Yf_toy c1 c2 c3 eps * MR_steep_inv d1 d2 d3 eps * (Yf_toy c1 c2 c3 eps)ᵀ) =
        Matrix.diagonal ![-(c1 ^ 2 / d1), -(c2 ^ 2 / d2), -(c3 ^ 2 / d3)] ∧
      -(Yf_toy c1 c2 c3 eps * MR_flat_inv d1 d2 d3 * (Yf_toy c1 c2 c3 eps)ᵀ) =
        Matrix.diagonal ![-(c1 ^ 2 / d1) * eps ^ 4, -(c2 ^ 2 / d2) * eps ^ 2, -(c3 ^ 2 / d3)]) := by
  refine ⟨E10_126bar_diagonal_nuC_real_roots, fun m => ?_,
    E10_126bar_relative_GeorgiJarlskog_minusThree, fun c1 c2 c3 d1 d2 d3 eps hd1 hd2 hd3 heps => ?_⟩
  · obtain ⟨h1, h2, _, _, _, h6, h7⟩ := Y126_diag_symm_rank1_vs_skew3_rank2 m
    exact ⟨h1, h2, h6, h7⟩
  · obtain ⟨hs, _, hst, hfl, _⟩ := seesaw_separation_algebraic_theorem c1 c2 c3 d1 d2 d3 eps hd1 hd2 hd3 heps
    exact ⟨hs, hst, hfl⟩


/-! ## §4 Combined Clean-Crystal Headline Theorem & Axiom Audit (`W3-3`, `W4-1`) -/

/-- **Combined Headline Theorem (`E10_UnimodularDecoupling_SupertraceParity_And_126YukawaGJ`):**
Bundles all clean-crystal results of §§1-3:
1. Unimodular `4 x 4` FLRW (`det g_U = -1`), strict `T_tf` vacuum-energy decoupling (`0` exact
   residual for all `rho_vac`), Bianchi integration constant `Lambda_int` (`Lambda_int -> Lambda_int - 8 pi G rho_vac`),
   `864`-site `FCC12` zero-mean decoupling, and `E_{10}` `SL(10)` tracelessness vs `alpha_2` (`-1/3`).
2. Exact `E_8` `112 B` vs `128 F` roots (plus `+8` Cartan integer offset giving `N_B - N_F = -8`)
   and `7 : 8` (`28 : 32`) quadratic design for BOTH `P_F` and `D_8`, all-orders `wD8toPF` equivalence,
   `E_8` shell match to `theta_4(q)^8`, truncated `q`-series evaluation of the textbook `L = 0, 1, 2, 3`
   supertrace dichotomy (`prodOddMinus8 M` strictly alternating to all orders `M` vs `L = 2` strictly
   negative for `f = 0..10`), and `s_{10}` `(L, f) <-> (f, L)` duality.
3. Exact `E_{10}` symmetric `(126bar, 10)` diagonal `nu^c_i nu^c_i` real roots at `(1, 3)`,
   symmetric rank-1 `(0, 0, m)` lift vs skew rank-2, exact relative Georgi-Jarlskog `-3` from
   `E_{10}` `epsTits10` descent (`+3 / (-1) = -3`) and `(B - L)`, and exact seesaw separation
   algebraic theorem. -/
theorem E10_UnimodularDecoupling_SupertraceParity_And_126YukawaGJ :
    ((∀ a : ℝ, a ≠ 0 → (gFLRW_U a).det = -1 ∧ gFLRW_U a * gFLRW_UInv a = 1) ∧
     (∀ (g gInv T : Matrix (Fin 4) (Fin 4) ℝ) (Ttr rho_vac : ℝ),
       (gInvᵀ = gInv → gInv * g = 1 →
         tensorTrace4 gInv (T - rho_vac • g) = tensorTrace4 gInv T - 4 * rho_vac) ∧
       T_tf g (T - rho_vac • g) (Ttr - 4 * rho_vac) = T_tf g T Ttr) ∧
     (∀ (G : ℝ) (a a' a'' rho rho' P : ℝ → ℝ),
       (∀ t, a t ≠ 0) → (∀ t, HasDerivAt a (a' t) t) → (∀ t, HasDerivAt a' (a'' t) t) →
       (∀ t, HasDerivAt rho (rho' t) t) →
       (∀ t, a'' t / a t - (a' t / a t) ^ 2 = -4 * Real.pi * G * (rho t + P t)) →
       (∀ t, HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t) →
       (∃ Lambda_int : ℝ, ∀ t, 3 * (a' t / a t) ^ 2 - 8 * Real.pi * G * rho t = Lambda_int)) ∧
     (Fintype.card FCC12 = 864 ∧
       (∀ (φ : FCC12 → ℝ) (c : ℝ), lapFCC (fun x => φ x + c) = lapFCC φ) ∧
       (∀ (ρ : FCC12 → ℝ) (c : ℝ) (x : FCC12),
         (ρ x + c) - meanFCC (fun y => ρ y + c) = ρ x - meanFCC ρ)) ∧
     ((∀ k : Fin 10, k ≠ 1 →
        ∑ i : Fin 10, (PhiDW_Q *ᵥ (fun l => (eVec 10 k l : ℚ))) i = 0) ∧
      ∑ i : Fin 10, (PhiDW_Q *ᵥ (fun l => (eVec 10 1 l : ℚ))) i = -(1 / 3 : ℚ))) ∧
    ((pfPlusRoots.length = 112 ∧ pfMinusRoots.length = 128 ∧
      d8BosonRoots.length = 112 ∧ d8FermionRoots.length = 128) ∧
     (∀ x y : Fin 8 → ℤ,
       pair8 (wD8toPF x) (wD8toPF y) = pair8 x y ∧ (wD8toPF x) 5 % 2 = x 0 % 2) ∧
     ((List.range 7).map fun h => coeffAt (thetaPFSeries 13) h) =
       [1, -16, 112, -448, 1136, -2016, 3136] ∧
     (Z1_strSeries 12 = [1, -8, 28, -64, 134, -288, 568, -1024, 1809, -3152, 5316, -8704] ∧
       (∀ M : ℕ, ∀ k ≤ 8 * (M + 1), 0 < (-1 : ℤ) ^ k * (prodOddMinus8 M).coeff k)) ∧
     ((mult2Series 12).take 9 = [1, 8, 44, 192, 727, 2472, 7747, 22712, 63020] ∧
       ((List.range 11).map b_L2) =
         [-8, -64, -296, -1080, -3384, -9496, -24568, -59584, -137048, -301600, -639128] ∧
       ∀ f : Fin 11, b_L2 f.val < 0) ∧
     (∀ (x : Fin 8 → ℤ) (L f : ℤ),
       sE 10 9 (makeV10 x L f) = makeV10 x f L ∧
       (IsRoot (cartanE 10) (makeV10 x L f) ↔ IsRoot (cartanE 10) (makeV10 x f L)))) ∧
    ((∀ i : Fin 3,
       IsRoot (cartanE 10) (nuCDiag13 i) ∧ nrmE 10 (nuCDiag13 i) = 2 ∧
       nuCDiag13 i 9 = 1 ∧ nuCDiag13 i 8 - nuCDiag13 i 9 = 3 ∧
       d5Labels10 (nuCDiag13 i) = ![0, 0, 0, 0, 2]) ∧
     (∀ m : ℝ, m ≠ 0 →
       (Y126_diag m)ᵀ = Y126_diag m ∧
       Module.finrank ℝ (LinearMap.range (Y126_diag m).mulVecLin) = 1) ∧
     GJ126_Prop ∧
     GJ10_Prop ∧
     ((3 : ℚ) / (-1 : ℚ) = -3) ∧
     (∀ c1 c2 c3 d1 d2 d3 eps : ℝ, d1 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 → eps ≠ 0 →
       -(Yf_toy c1 c2 c3 eps * MR_steep_inv d1 d2 d3 eps * (Yf_toy c1 c2 c3 eps)ᵀ) =
         Matrix.diagonal ![-(c1 ^ 2 / d1), -(c2 ^ 2 / d2), -(c3 ^ 2 / d3)] ∧
       -(Yf_toy c1 c2 c3 eps * MR_flat_inv d1 d2 d3 * (Yf_toy c1 c2 c3 eps)ᵀ) =
         Matrix.diagonal ![-(c1 ^ 2 / d1) * eps ^ 4, -(c2 ^ 2 / d2) * eps ^ 2, -(c3 ^ 2 / d3)])) := by
  have s1 := UnimodularFLRW_BianchiLambdaInt_FCC12ZeroMean_And_E10SL10Traceless
  have s2 := E8_PF_D8_ParityEquivalence_And_E10_PetersonSupertraceDichotomy
  have s3 := E10_Symmetric126_Rank1_GeorgiJarlskogMinus3_And_SeesawSeparation
  refine ⟨⟨s1.1, s1.2.2.1, ?_, ⟨s1.2.2.2.2.2.1.1, s1.2.2.2.2.2.1.2.2.1, s1.2.2.2.2.2.1.2.2.2.2.2⟩,
      ⟨s1.2.2.2.2.2.2.2.1, s1.2.2.2.2.2.2.2.2⟩⟩,
    ⟨⟨s2.1.1, s2.1.2.1, s2.1.2.2.1, s2.1.2.2.2.1⟩, fun x y => ⟨(s2.2.2.1 x y).2.2.1, (s2.2.2.1 x y).2.2.2⟩,
      s2.2.2.2.1.2.1, ⟨s2.2.2.2.2.1.1, s2.2.2.2.2.1.2.2.2⟩, s2.2.2.2.2.2.1,
      fun x L f => ⟨(s2.2.2.2.2.2.2 0 0 x L f).2.1, (s2.2.2.2.2.2.2 0 0 x L f).2.2.1⟩⟩,
    ⟨fun i => ⟨(s3.1.1 i).2.2.1, (s3.1.1 i).2.2.2.1, (s3.1.1 i).2.2.2.2.1, (s3.1.1 i).2.2.2.2.2.1,
        (s3.1.1 i).2.2.2.2.2.2⟩,
      fun m hm => ⟨(s3.2.1 m).1, (s3.2.1 m).2.2.1 hm⟩,
      s3.2.2.1.2.1, s3.2.2.1.2.2.1, by norm_num,
      fun c1 c2 c3 d1 d2 d3 eps hd1 hd2 hd3 heps =>
        ⟨(s3.2.2.2 c1 c2 c3 d1 d2 d3 eps hd1 hd2 hd3 heps).2.1,
         (s3.2.2.2 c1 c2 c3 d1 d2 d3 eps hd1 hd2 hd3 heps).2.2⟩⟩⟩
  · intro G a a' a'' rho rho' P ha0 ha ha' hrho htf hcont
    exact (s1.2.2.2.2.1 G a a' a'' rho rho' P ha0 ha ha' hrho htf hcont).2.1

#print axioms E10_UnimodularDecoupling_SupertraceParity_And_126YukawaGJ

end Reached.E10Symmetric126YukawaAndPetersonSupertrace
