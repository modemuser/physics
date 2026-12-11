import Mathlib
import Physics.SpaceTime.Core
import Reached.CoulombAndPeierls
import Reached.DiscreteMaxwellFCC
import Reached.LightConeAndLocality
import Reached.Photon

/-!
# Newtonian Gravity and Gravitational Redshift

**Records:** CRY-083, CRY-084, CRY-442
**Shows:**
- Proves the main results (fin3_cases, dot3R_self_nonneg, const_of_hasDerivAt_zero, hasDerivAt_dot3R, has Deriv At inv r Norm3, d1InvR_x_deriv2, phiN_x_second_deriv, NewtonGravity_InverseSquare_Gauss_KeplerLRL_And_WEP) on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.NewtonAndRedshift

open Matrix BigOperators Filter Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Reached.CoulombAndPeierls
open Reached.DiscreteMaxwellFCC
open Reached.LightConeAndLocality
open Reached.Photon

/-! ## §1. Continuum Newtonian gravity, WEP, 3D harmonicity, and Kepler/LRL conservation -/

/-- Radial Newtonian gravitational potential `-(G * M) / r`. -/
noncomputable def Phi_N (G M r : ℝ) : ℝ := -(G * M) / r

/-- Radial Newtonian gravitational field magnitude `G * M / r^2`. -/
noncomputable def g_N (G M r : ℝ) : ℝ := G * M / r ^ 2

/-- Cartesian `3D` Newtonian potential slice `a ↦ -(G * M) / sqrt(a^2 + b^2 + c^2)`. -/
noncomputable def Phi_N_x (G M b c a : ℝ) : ℝ := -(G * M) * invR_x b c a

/-- Euclidean `L^2` norm on `Fin 3 → ℝ` (distinct from Mathlib's sup norm on `Pi` types). -/
noncomputable def rNorm3 (u : Fin 3 → ℝ) : ℝ := Real.sqrt (dot3R u u)

/-- Squared circular orbital speed `v_circ^2 = G * M / r`. -/
noncomputable def vCircSq (G M r : ℝ) : ℝ := G * M / r

/-- Squared circular orbital period `T^2 = 4 * pi^2 * r^3 / (G * M)` (Kepler's Third Law). -/
noncomputable def keplerPeriodSq (G M r : ℝ) : ℝ := 4 * Real.pi ^ 2 * r ^ 3 / (G * M)

/-- Squared parabolic escape speed `v_esc^2 = 2 * G * M / r`. -/
noncomputable def vEscSq (G M r : ℝ) : ℝ := 2 * G * M / r

/-- Specific Kepler orbital energy `(1/2) * |v|^2 - G * M / |r|`. -/
noncomputable def E_orb (G M : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dot3R (v t) (v t) - G * M / rNorm3 (r t)

/-- Specific angular momentum vector `L = r x v`. -/
def L_orb (r v : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  cross3 (r t) (v t)

/-- Specific Laplace-Runge-Lenz vector `A = v x L - (G * M / |r|) * r`. -/
noncomputable def A_LRL (G M : ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ :=
  cross3 (v t) (L_orb r v t) i - (G * M / rNorm3 (r t)) * r t i

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma dot3R_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot3R u u := by
  unfold dot3R
  rw [Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t t₀ : ℝ) :
    f t = f t₀ := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  rcases le_total t₀ t with hle | hle
  · exact constant_of_has_deriv_right_zero hcont.continuousOn
      (fun x _ => (hf x).hasDerivWithinAt) t ⟨hle, le_rfl⟩
  · exact (constant_of_has_deriv_right_zero hcont.continuousOn
      (fun x _ => (hf x).hasDerivWithinAt) t₀ ⟨hle, le_rfl⟩).symm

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

private lemma hasDerivAt_inv_rNorm3 {r v : ℝ → Fin 3 → ℝ}
    (hrv : ∀ t i, HasDerivAt (fun s => r s i) (v t i) t)
    (hr0 : ∀ t, rNorm3 (r t) ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => 1 / rNorm3 (r s)) (-dot3R (r t) (v t) / rNorm3 (r t) ^ 3) t := by
  have hdot_pos : 0 < dot3R (r t) (r t) := by
    rcases (dot3R_self_nonneg (r t)).eq_or_lt with h0 | hpos
    · exfalso; apply hr0 t; unfold rNorm3; rw [← h0, Real.sqrt_zero]
    · exact hpos
  have hdot := hasDerivAt_dot3R (hrv t) (hrv t)
  have hsq : HasDerivAt (fun s => rNorm3 (r s))
      ((dot3R (v t) (r t) + dot3R (r t) (v t)) / (2 * rNorm3 (r t))) t :=
    hdot.sqrt hdot_pos.ne'
  have hdot_sym : dot3R (v t) (r t) = dot3R (r t) (v t) := by
    unfold dot3R; simp only [Fin.sum_univ_three]; ring
  have hr_deriv : HasDerivAt (fun s => rNorm3 (r s)) (dot3R (r t) (v t) / rNorm3 (r t)) t := by
    convert hsq using 1
    rw [hdot_sym]
    field_simp [hr0 t]; ring
  have hinv := (hasDerivAt_const t (1 : ℝ)).fun_div hr_deriv (hr0 t)
  convert hinv using 1
  field_simp [hr0 t]; ring

private lemma d1InvR_x_deriv2 (a b c : ℝ) (hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (d1InvR_x b c)
      ((2 * a ^ 2 - b ^ 2 - c ^ 2) / ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a := by
  have hR_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hpos
  have hS : HasDerivAt (fun u : ℝ => u ^ 2 + b ^ 2 + c ^ 2) (2 * a) a := by
    have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * a) a := by
      simpa using (hasDerivAt_id a).fun_pow 2
    exact (hpow.add_const (b ^ 2)).add_const (c ^ 2)
  have hR : HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + b ^ 2 + c ^ 2))
      (a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a := by
    have hraw := hS.sqrt hpos.ne'
    convert hraw using 1
    field_simp [hR_pos.ne']
  have hSR : HasDerivAt (fun u : ℝ => (u ^ 2 + b ^ 2 + c ^ 2) * Real.sqrt (u ^ 2 + b ^ 2 + c ^ 2))
      (3 * a * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a := by
    have hmul := hS.fun_mul hR
    convert hmul using 1
    field_simp [hR_pos.ne']
    rw [Real.sq_sqrt hpos.le]
    ring
  have hnum : HasDerivAt (fun u : ℝ => -u) (-1) a := (hasDerivAt_id a).neg
  have hq := hnum.fun_div hSR (mul_ne_zero hpos.ne' hR_pos.ne')
  have hfun : d1InvR_x b c = fun u : ℝ =>
      -u / ((u ^ 2 + b ^ 2 + c ^ 2) * Real.sqrt (u ^ 2 + b ^ 2 + c ^ 2)) := rfl
  rw [hfun]
  convert hq using 1
  field_simp [hpos.ne', hR_pos.ne']
  ring

private lemma phiN_x_second_deriv (G M a b c : ℝ) (hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    deriv^[2] (Phi_N_x G M b c) a =
      -(G * M) * ((2 * a ^ 2 - b ^ 2 - c ^ 2) /
        ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) := by
  let U : Set ℝ := {u | 0 < u ^ 2 + b ^ 2 + c ^ 2}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (((continuous_pow 2).add continuous_const).add continuous_const)
  have hev : deriv (Phi_N_x G M b c) =ᶠ[nhds a] fun u => -(G * M) * d1InvR_x b c u := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hpos) fun u hu => ?_
    have hd1 := (CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.2.2 u b c hu).1
    exact (hd1.const_mul (-(G * M))).deriv
  have hd2 : HasDerivAt (fun u => -(G * M) * d1InvR_x b c u)
      (-(G * M) * ((2 * a ^ 2 - b ^ 2 - c ^ 2) /
        ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)))) a :=
    (d1InvR_x_deriv2 a b c hpos).const_mul (-(G * M))
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
    Filter.EventuallyEq.deriv_eq hev, hd2.deriv]

/-- **Theorem 1 (`CRY-083` / `STA-035`):** Inverse-square Newtonian gravity, spherical Gauss flux,
`3D` Cartesian harmonicity, Weak Equivalence Principle (WEP), circular orbit & Kepler's Third Law,
escape speed, and exact `3D` `C^2` Kepler ODE conservation of orbital energy `E_orb`, angular
momentum `L_orb`, and Laplace-Runge-Lenz vector `A_LRL` with exact conic-section equation. -/
theorem NewtonGravity_InverseSquare_Gauss_KeplerLRL_And_WEP :
    (∀ G M r lam : ℝ, 0 < r → 0 < lam →
      Phi_N G M r = -Phi_coul (4 * Real.pi * G * M) r ∧
      g_N G M r = E_coul (4 * Real.pi * G * M) r ∧
      HasDerivAt (Phi_N G M) (g_N G M r) r ∧
      HasDerivAt (g_N G M) (-2 * G * M / r ^ 3) r ∧
      (-2 * G * M / r ^ 3) + (2 / r) * g_N G M r = 0 ∧
      g_N G M (lam * r) = g_N G M r / lam ^ 2 ∧
      -(4 * Real.pi * r ^ 2 * g_N G M r) = -(4 * Real.pi * G * M)) ∧
    (∀ G M x y z : ℝ, 0 < x ^ 2 + y ^ 2 + z ^ 2 →
      deriv^[2] (fun u => Phi_N_x G M y z u) x +
      deriv^[2] (fun v => Phi_N_x G M x z v) y +
      deriv^[2] (fun w => Phi_N_x G M x y w) z = 0) ∧
    ((∀ m G M r : ℝ, 0 < m → 0 < r →
        let F : ℝ → ℝ := fun x => m * (-g_N G M x)
        F r / m = -g_N G M r) ∧
      (∀ G M r v : ℝ, 0 < G → 0 < M → 0 < r →
        (v ^ 2 / r = g_N G M r ↔ v ^ 2 = vCircSq G M r)) ∧
      (∀ G M r T v : ℝ, 0 < G → 0 < M → 0 < r → 0 < v →
        v ^ 2 = vCircSq G M r → T = 2 * Real.pi * r / v →
        T ^ 2 = keplerPeriodSq G M r) ∧
      (∀ G M r v : ℝ, 0 < G → 0 < M → 0 < r →
        (((1 / 2 : ℝ) * v ^ 2 + Phi_N G M r = 0 ↔ v ^ 2 = vEscSq G M r) ∧
          vEscSq G M r = 2 * vCircSq G M r))) ∧
    (∀ (G M : ℝ) (r v a : ℝ → Fin 3 → ℝ),
      (∀ t i, HasDerivAt (fun s => r s i) (v t i) t) →
      (∀ t i, HasDerivAt (fun s => v s i) (a t i) t) →
      (∀ t, rNorm3 (r t) ≠ 0) →
      (∀ t i, a t i = -(G * M / rNorm3 (r t) ^ 3) * r t i) →
      ∀ t : ℝ,
        E_orb G M r v t = E_orb G M r v 0 ∧
        L_orb r v t = L_orb r v 0 ∧
        dot3R (r t) (L_orb r v t) = 0 ∧
        (∀ i : Fin 3, A_LRL G M r v t i = A_LRL G M r v 0 i) ∧
        dot3R (r t) (A_LRL G M r v t) = dot3R (L_orb r v t) (L_orb r v t) - G * M * rNorm3 (r t)) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G M r lam hr hlam
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hcoul := CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.2.1
      (4 * Real.pi * G * M) r lam hr hlam
    have hphi_eq : Phi_N G M r = -Phi_coul (4 * Real.pi * G * M) r := by
      unfold Phi_N Phi_coul; field_simp [hr.ne', hpi.ne']
    have hg_eq : g_N G M r = E_coul (4 * Real.pi * G * M) r := by
      unfold g_N E_coul; field_simp [hr.ne', hpi.ne']
    have hd_phi : HasDerivAt (Phi_N G M) (g_N G M r) r := by
      have hid : HasDerivAt (fun u : ℝ => u) 1 r := hasDerivAt_id r
      have hd := (hasDerivAt_const r (-(G * M))).fun_div hid hr.ne'
      have hfun : (fun u : ℝ => -(G * M) / u) = Phi_N G M := rfl
      rw [hfun] at hd
      refine hd.congr_deriv ?_
      unfold g_N; ring
    have hd_g : HasDerivAt (g_N G M) (-2 * G * M / r ^ 3) r := by
      have hid : HasDerivAt (fun u : ℝ => u) 1 r := hasDerivAt_id r
      have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
        simpa using hid.fun_pow 2
      have hd := (hasDerivAt_const r (G * M)).fun_div hpow (pow_ne_zero 2 hr.ne')
      have hfun : (fun u : ℝ => G * M / u ^ 2) = g_N G M := rfl
      rw [hfun] at hd
      refine hd.congr_deriv ?_
      field_simp [hr.ne']; try ring
    have hrad_lap : (-2 * G * M / r ^ 3) + (2 / r) * g_N G M r = 0 := by
      unfold g_N; field_simp [hr.ne']; ring
    have hscale : g_N G M (lam * r) = g_N G M r / lam ^ 2 := by
      unfold g_N; field_simp [hr.ne', hlam.ne']
    have hflux : -(4 * Real.pi * r ^ 2 * g_N G M r) = -(4 * Real.pi * G * M) := by
      rw [hg_eq, hcoul.1]
    exact ⟨hphi_eq, hg_eq, hd_phi, hd_g, hrad_lap, hscale, hflux⟩
  · intro G M x y z hxyz
    have hyxz : 0 < y ^ 2 + x ^ 2 + z ^ 2 := by linarith
    have hzxy : 0 < z ^ 2 + x ^ 2 + y ^ 2 := by linarith
    have hx2 := phiN_x_second_deriv G M x y z hxyz
    have hy2 := phiN_x_second_deriv G M y x z hyxz
    have hz2 := phiN_x_second_deriv G M z x y hzxy
    have hy_swap : (fun v => Phi_N_x G M x z v) = Phi_N_x G M x z := rfl
    have hxy_fn : (fun v => Phi_N_x G M x z v) = Phi_N_x G M x z := rfl
    have hy_eq : deriv^[2] (fun v => Phi_N_x G M x z v) y = deriv^[2] (Phi_N_x G M x z) y := rfl
    have hz_eq : deriv^[2] (fun w => Phi_N_x G M x y w) z = deriv^[2] (Phi_N_x G M x y) z := rfl
    rw [show (fun u => Phi_N_x G M y z u) = Phi_N_x G M y z from rfl, hy_eq, hz_eq, hx2, hy2, hz2]
    rw [show y ^ 2 + x ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring,
        show z ^ 2 + x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring]
    ring
  · intro m G M r hm _hr
    dsimp only; field_simp [hm.ne']
  · intro G M r v _hG _hM hr
    unfold g_N vCircSq
    constructor <;> intro h
    · calc v ^ 2 = r * (v ^ 2 / r) := by field_simp [hr.ne']
        _ = r * (G * M / r ^ 2) := by rw [h]
        _ = G * M / r := by field_simp [hr.ne']
    · rw [h]; field_simp [hr.ne']
  · intro G M r T v hG hM hr hv hvc hT
    unfold keplerPeriodSq vCircSq at *
    rw [hT, div_pow, hvc]
    field_simp [hG.ne', hM.ne', hr.ne', hv.ne']; ring
  · intro G M r v hG hM hr
    unfold Phi_N vEscSq vCircSq
    constructor
    · constructor <;> intro h
      · have h1 : (1 / 2 : ℝ) * v ^ 2 = G * M / r := by
          calc (1 / 2 : ℝ) * v ^ 2 = -(-(G * M) / r) := eq_neg_of_add_eq_zero_left h
            _ = G * M / r := by ring
        linarith [h1, show 2 * G * M / r = 2 * (G * M / r) by ring]
      · rw [h]; field_simp [hr.ne']; ring
    · ring
  · intro G M r v a hrv hva hr0 hkepler
    have hE_deriv : ∀ t, HasDerivAt (E_orb G M r v) 0 t := by
      intro t
      have hvv := hasDerivAt_dot3R (hva t) (hva t)
      have hinv := hasDerivAt_inv_rNorm3 hrv hr0 t
      have hE := ((hvv.const_mul (1 / 2 : ℝ)).fun_sub (hinv.const_mul (G * M)))
      have hfun : (fun s => (1 / 2 : ℝ) * dot3R (v s) (v s) - G * M * (1 / rNorm3 (r s))) =
          E_orb G M r v := by
        funext s; unfold E_orb; ring
      rw [hfun] at hE
      convert hE using 1
      have hsym : dot3R (a t) (v t) = dot3R (v t) (a t) := by
        unfold dot3R; simp only [Fin.sum_univ_three]; ring
      have har : dot3R (a t) (v t) = -(G * M / rNorm3 (r t) ^ 3) * dot3R (r t) (v t) := by
        unfold dot3R; simp only [Fin.sum_univ_three, hkepler t]; ring
      rw [← hsym, har]
      field_simp [hr0 t]; ring
    have hE_const : ∀ t, E_orb G M r v t = E_orb G M r v 0 :=
      fun t => const_of_hasDerivAt_zero hE_deriv t 0
    have hL_deriv : ∀ t i, HasDerivAt (fun s => L_orb r v s i) 0 t := by
      intro t i
      rcases fin3_cases i with rfl | rfl | rfl
      · have hd := ((hrv t 1).fun_mul (hva t 2)).fun_sub ((hrv t 2).fun_mul (hva t 1))
        have hfun : (fun s => r s 1 * v s 2 - r s 2 * v s 1) = (fun s => L_orb r v s 0) := by
          funext s; rfl
        rw [hfun] at hd
        refine hd.congr_deriv ?_
        simp only [hkepler t]; ring
      · have hd := ((hrv t 2).fun_mul (hva t 0)).fun_sub ((hrv t 0).fun_mul (hva t 2))
        have hfun : (fun s => r s 2 * v s 0 - r s 0 * v s 2) = (fun s => L_orb r v s 1) := by
          funext s; rfl
        rw [hfun] at hd
        refine hd.congr_deriv ?_
        simp only [hkepler t]; ring
      · have hd := ((hrv t 0).fun_mul (hva t 1)).fun_sub ((hrv t 1).fun_mul (hva t 0))
        have hfun : (fun s => r s 0 * v s 1 - r s 1 * v s 0) = (fun s => L_orb r v s 2) := by
          funext s; rfl
        rw [hfun] at hd
        refine hd.congr_deriv ?_
        simp only [hkepler t]; ring
    have hL_const : ∀ t, L_orb r v t = L_orb r v 0 := by
      intro t; ext i; exact const_of_hasDerivAt_zero (fun s => hL_deriv s i) t 0
    have hA_deriv : ∀ i : Fin 3, ∀ t, HasDerivAt (fun s => A_LRL G M r v s i) 0 t := by
      intro i t
      let L₀ := L_orb r v 0
      have hA_eq : (fun s => A_LRL G M r v s i) =
          (fun s => cross3 (v s) L₀ i - (G * M * (1 / rNorm3 (r s))) * r s i) := by
        funext s; unfold A_LRL; dsimp only [L₀]; rw [hL_const s]; ring
      rw [hA_eq]
      have hinv := (hasDerivAt_inv_rNorm3 hrv hr0 t).const_mul (G * M)
      have hterm2 := hinv.fun_mul (hrv t i)
      have hR2 : rNorm3 (r t) ^ 2 = dot3R (r t) (r t) :=
        Real.sq_sqrt (dot3R_self_nonneg (r t))
      rcases fin3_cases i with rfl | rfl | rfl
      · have hterm1 := ((hva t 1).mul_const (L₀ 2)).fun_sub ((hva t 2).mul_const (L₀ 1))
        have hd := hterm1.fun_sub hterm2
        have hfun : (fun s => (v s 1 * L₀ 2 - v s 2 * L₀ 1) - G * M * (1 / rNorm3 (r s)) * r s 0) =
            (fun s => cross3 (v s) L₀ 0 - G * M * (1 / rNorm3 (r s)) * r s 0) := by
          funext s; rfl
        rw [hfun] at hd
        refine hd.congr_deriv ?_
        have hL2 : L₀ 2 = r t 0 * v t 1 - r t 1 * v t 0 := by
          change (L_orb r v 0) 2 = _; rw [← hL_const t]; rfl
        have hL1 : L₀ 1 = r t 2 * v t 0 - r t 0 * v t 2 := by
          change (L_orb r v 0) 1 = _; rw [← hL_const t]; rfl
        rw [hL2, hL1, hkepler t 1, hkepler t 2]
        field_simp [hr0 t]
        rw [hR2]
        unfold dot3R; simp only [Fin.sum_univ_three]; ring
      · have hterm1 := ((hva t 2).mul_const (L₀ 0)).fun_sub ((hva t 0).mul_const (L₀ 2))
        have hd := hterm1.fun_sub hterm2
        have hfun : (fun s => (v s 2 * L₀ 0 - v s 0 * L₀ 2) - G * M * (1 / rNorm3 (r s)) * r s 1) =
            (fun s => cross3 (v s) L₀ 1 - G * M * (1 / rNorm3 (r s)) * r s 1) := by
          funext s; rfl
        rw [hfun] at hd
        refine hd.congr_deriv ?_
        have hL0 : L₀ 0 = r t 1 * v t 2 - r t 2 * v t 1 := by
          change (L_orb r v 0) 0 = _; rw [← hL_const t]; rfl
        have hL2 : L₀ 2 = r t 0 * v t 1 - r t 1 * v t 0 := by
          change (L_orb r v 0) 2 = _; rw [← hL_const t]; rfl
        rw [hL0, hL2, hkepler t 2, hkepler t 0]
        field_simp [hr0 t]
        rw [hR2]
        unfold dot3R; simp only [Fin.sum_univ_three]; ring
      · have hterm1 := ((hva t 0).mul_const (L₀ 1)).fun_sub ((hva t 1).mul_const (L₀ 0))
        have hd := hterm1.fun_sub hterm2
        have hfun : (fun s => (v s 0 * L₀ 1 - v s 1 * L₀ 0) - G * M * (1 / rNorm3 (r s)) * r s 2) =
            (fun s => cross3 (v s) L₀ 2 - G * M * (1 / rNorm3 (r s)) * r s 2) := by
          funext s; rfl
        rw [hfun] at hd
        refine hd.congr_deriv ?_
        have hL1 : L₀ 1 = r t 2 * v t 0 - r t 0 * v t 2 := by
          change (L_orb r v 0) 1 = _; rw [← hL_const t]; rfl
        have hL0 : L₀ 0 = r t 1 * v t 2 - r t 2 * v t 1 := by
          change (L_orb r v 0) 0 = _; rw [← hL_const t]; rfl
        rw [hL1, hL0, hkepler t 0, hkepler t 1]
        field_simp [hr0 t]
        rw [hR2]
        unfold dot3R; simp only [Fin.sum_univ_three]; ring
    intro t
    refine ⟨hE_const t, hL_const t, ?_, fun i => const_of_hasDerivAt_zero (hA_deriv i) t 0, ?_⟩
    · unfold dot3R L_orb cross3; simp [Fin.sum_univ_three]; ring
    · have hR2 : rNorm3 (r t) ^ 2 = dot3R (r t) (r t) :=
        Real.sq_sqrt (dot3R_self_nonneg (r t))
      have hbac : dot3R (r t) (fun i => cross3 (v t) (L_orb r v t) i) =
          dot3R (L_orb r v t) (L_orb r v t) := by
        unfold dot3R L_orb cross3; simp [Fin.sum_univ_three]; ring
      have hlin : dot3R (r t) (A_LRL G M r v t) =
          dot3R (r t) (fun i => cross3 (v t) (L_orb r v t) i) -
            (G * M / rNorm3 (r t)) * dot3R (r t) (r t) := by
        unfold dot3R A_LRL; simp only [Fin.sum_univ_three]; ring
      rw [hlin, hbac, ← hR2]
      field_simp [hr0 t]

/-! ## §2. Discrete Poisson gravity on `FCC12` (`864` sites) and `DwellFlip` free fall -/

/-- Localized `Part5.lean` core-plus-shell Newtonian potential on `FCC12`: `-(G * M) * phiPoint0FCC`. -/
def Phi_core_FCC (G M : ℝ) (x : FCC12) : ℝ := -(G * M) * phiPoint0FCC x

/-- Exact rational denominator `D = 86145268976807040` of the periodic zero-mean `FCC12` Green's function. -/
def greenDenom : ℕ := 86145268976807040

/-- Fold a lattice integer coordinate modulo `12` to `{0, 1, 2, 3, 4, 5, 6}`. -/
def fold12 (k : ℕ) : ℕ :=
  let m := k % 12
  if m ≤ 6 then m else 12 - m

/-- Exact `44`-orbit `O_h`-symmetric periodic `FCC12` Newtonian Green's numerator on sorted
folded coordinates `0 ≤ u0 ≤ u1 ≤ u2 ≤ 6` (`greenDenom * G_0(x)`). -/
def green0Ord3 : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 106067118693367229
  | 0, 0, 2 => 10247232529180265
  | 0, 0, 4 => 1358382504269201
  | 0, 0, 6 => -410951407761079
  | 0, 1, 1 => 20021554888987049
  | 0, 1, 3 => 3653593318729481
  | 0, 1, 5 => -147305270497351
  | 0, 2, 2 => 5344657840871573
  | 0, 2, 4 => 454307930265725
  | 0, 2, 6 => -839156825772427
  | 0, 3, 3 => 819885656898665
  | 0, 3, 5 => -1023338755783399
  | 0, 4, 4 => -1030661329097371
  | 0, 4, 6 => -1640402210473123
  | 0, 5, 5 => -1803318869016631
  | 0, 6, 6 => -2014856576211883
  | 1, 1, 2 => 7365664897104845
  | 1, 1, 4 => 867974981856053
  | 1, 1, 6 => -639128165007955
  | 1, 2, 3 => 1930267346954285
  | 1, 2, 5 => -648433235274403
  | 1, 3, 4 => -477147952054123
  | 1, 3, 6 => -1330071258235891
  | 1, 4, 5 => -1558192837036219
  | 1, 5, 6 => -1971067671169219
  | 2, 2, 2 => 2705731719905729
  | 2, 2, 4 => -231080833229719
  | 2, 2, 6 => -1200856828580191
  | 2, 3, 3 => -4452021683059
  | 2, 3, 5 => -1370500541856835
  | 2, 4, 4 => -1389966783630703
  | 2, 4, 6 => -1883046424980919
  | 2, 5, 5 => -2024137341977875
  | 2, 6, 6 => -2204611334842495
  | 3, 3, 4 => -1303950103662091
  | 3, 3, 6 => -1838814083835283
  | 3, 4, 5 => -2017483550783323
  | 3, 5, 6 => -2319513474099811
  | 4, 4, 4 => -2047152338361031
  | 4, 4, 6 => -2350420887798415
  | 4, 5, 5 => -2450871458507947
  | 4, 6, 6 => -2575609321715671
  | 5, 5, 6 => -2657327515258675
  | 6, 6, 6 => -2757032687685535
  | _, _, _ => 0

/-- Evaluate `green0` integer numerator on arbitrary `(i, j, k) : ℕ × ℕ × ℕ` by folding mod `12`
and sorting into `O_h` canonical order `u0 ≤ u1 ≤ u2`. -/
def green0Nat (i j k : ℕ) : ℤ :=
  let a := fold12 i
  let b := fold12 j
  let c := fold12 k
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  let (x', z1) := if x ≤ c then (x, c) else (c, x)
  let (y', z') := if y ≤ z1 then (y, z1) else (z1, y)
  green0Ord3 x' y' z'

/-- Sum of `green0Nat` over the `12` `FCC12` nearest neighbors of `(i, j, k)`. -/
def green0ShiftSumNat (i j k : ℕ) : ℤ :=
  green0Nat (i + 1) (j + 1) k +
  green0Nat (i + 1) (j + 11) k +
  green0Nat (i + 1) j (k + 1) +
  green0Nat (i + 1) j (k + 11) +
  green0Nat i (j + 1) (k + 1) +
  green0Nat i (j + 1) (k + 11) +
  green0Nat (i + 11) (j + 11) k +
  green0Nat (i + 11) (j + 1) k +
  green0Nat (i + 11) j (k + 11) +
  green0Nat (i + 11) j (k + 1) +
  green0Nat i (j + 11) (k + 11) +
  green0Nat i (j + 11) (k + 1)

/-- Discrete `12`-neighbor graph Laplacian numerator `(12 * G - sum_neighbors G)` at `(i, j, k)`. -/
def green0DiscreteLap (i j k : ℕ) : ℤ :=
  12 * green0Nat i j k - green0ShiftSumNat i j k

/-- Exact zero-mean periodic Newtonian lattice Green's function `G_0` on `FCC12`. -/
noncomputable def green0FCC (x : FCC12) : ℝ :=
  ((green0Nat (x.1 0).val (x.1 1).val (x.1 2).val : ℤ) : ℝ) / (greenDenom : ℝ)

/-- Exact zero-mean periodic Newtonian gravitational potential `Phi_FCC G M = -(G * M) * G_0` on `FCC12`. -/
noncomputable def Phi_FCC (G M : ℝ) (x : FCC12) : ℝ :=
  -(G * M) * green0FCC x

/-- Weak-field `DwellFlip` static-metric dispersion energy `sqrt(m^2 * (1 + 2 * phi) + p^2)`. -/
noncomputable def E_grav (m phi p : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 * (1 + 2 * phi) + p ^ 2)

/-- Squared weak-field `DwellFlip` static-metric dispersion `m^2 * (1 + 2 * phi) + p^2`. -/
def E_grav_sq (m phi p : ℝ) : ℝ :=
  m ^ 2 * (1 + 2 * phi) + p ^ 2

private def fccSiteNat (i j : Fin 12) (k : Fin 6) : Grid12 :=
  ![((i.val : ℕ) : ZMod 12), ((j.val : ℕ) : ZMod 12),
    ((2 * k.val + (i.val + j.val) % 2 : ℕ) : ZMod 12)]

private lemma fccSiteNat_mem (i j : Fin 12) (k : Fin 6) :
    fccSiteNat i j k ∈ fccSumHom.ker := by
  show halfMod12 (fccSiteNat i j k 0 + fccSiteNat i j k 1 + fccSiteNat i j k 2) = 0
  unfold fccSiteNat halfMod12
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hcast : ((i.val : ZMod 12) + (j.val : ZMod 12) +
      ((2 * k.val + (i.val + j.val) % 2 : ℕ) : ZMod 12)) =
      ((i.val + j.val + (2 * k.val + (i.val + j.val) % 2) : ℕ) : ZMod 12) := by
    push_cast; ring
  rw [hcast, map_natCast, ZMod.natCast_eq_zero_iff]
  exact ⟨(i.val + j.val) / 2 + k.val + (i.val + j.val) % 2, by omega⟩

private def fccEquivNat : (Fin 12 × Fin 12 × Fin 6) ≃ FCC12 where
  toFun p := ⟨fccSiteNat p.1 p.2.1 p.2.2, fccSiteNat_mem p.1 p.2.1 p.2.2⟩
  invFun x :=
    (⟨(x.1 0).val, ZMod.val_lt (x.1 0)⟩,
     ⟨(x.1 1).val, ZMod.val_lt (x.1 1)⟩,
     ⟨(x.1 2).val / 2, by have h := ZMod.val_lt (x.1 2); omega⟩)
  left_inv p := by
    rcases p with ⟨i, j, k⟩
    ext
    · simp [fccSiteNat, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    · simp [fccSiteNat, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
    · simp only [fccSiteNat, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        ZMod.val_natCast]
      have hlt : 2 * k.val + (i.val + j.val) % 2 < 12 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  right_inv x := by
    ext a
    rcases fin3_cases a with rfl | rfl | rfl
    · simp [fccSiteNat, ZMod.natCast_zmod_val]
    · simp [fccSiteNat, ZMod.natCast_zmod_val]
    · simp only [fccSiteNat, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hx : halfMod12 (x.1 0 + x.1 1 + x.1 2) = 0 := x.2
      unfold halfMod12 at hx
      have hcast : x.1 0 + x.1 1 + x.1 2 =
          (((x.1 0).val + (x.1 1).val + (x.1 2).val : ℕ) : ZMod 12) := by
        push_cast; simp only [ZMod.natCast_zmod_val]
      rw [hcast, map_natCast, ZMod.natCast_eq_zero_iff] at hx
      have heven : 2 * ((x.1 2).val / 2) + ((x.1 0).val + (x.1 1).val) % 2 = (x.1 2).val := by
        rcases hx with ⟨q, hq⟩; omega
      rw [heven, ZMod.natCast_zmod_val]

private lemma green0Nat_sum_zero_check :
    ((List.finRange 12).map fun i : Fin 12 =>
      ((List.finRange 12).map fun j : Fin 12 =>
        ((List.finRange 6).map fun k : Fin 6 =>
          green0Nat i.val j.val (2 * k.val + (i.val + j.val) % 2)).sum).sum).sum = 0 := by
  decide +kernel

private lemma green0Nat_lap_check :
    ∀ (i : Fin 12) (j : Fin 12) (k : Fin 6),
      green0DiscreteLap i.val j.val (2 * k.val + (i.val + j.val) % 2) =
        if i = 0 ∧ j = 0 ∧ k = 0 then (1032546765652562160 : ℤ) else (-1196462069122320 : ℤ) := by
  decide +kernel

private lemma green0Nat_max_check :
    ∀ (i : Fin 12) (j : Fin 12) (k : Fin 6),
      ¬ (i = 0 ∧ j = 0 ∧ k = 0) →
        green0Nat i.val j.val (2 * k.val + (i.val + j.val) % 2) < (106067118693367229 : ℤ) := by
  decide +kernel

private lemma green0Nat_mod (a b c : ℕ) :
    green0Nat (a % 12) (b % 12) (c % 12) = green0Nat a b c := by
  unfold green0Nat fold12
  simp only [Nat.mod_mod]

private lemma green0FCC_sum_zero : ∑ x : FCC12, green0FCC x = 0 := by
  have h0 : ∑ x : FCC12, green0Nat (x.1 0).val (x.1 1).val (x.1 2).val = 0 := by
    rw [← Equiv.sum_comp fccEquivNat]
    simp only [Fintype.sum_prod_type]
    have hev : ∀ (i : Fin 12) (j : Fin 12) (k : Fin 6),
        green0Nat ((fccEquivNat (i, j, k)).1 0).val ((fccEquivNat (i, j, k)).1 1).val
          ((fccEquivNat (i, j, k)).1 2).val =
          green0Nat i.val j.val (2 * k.val + (i.val + j.val) % 2) := by
      intro i j k
      simp only [fccEquivNat, Equiv.coe_fn_mk, fccSiteNat, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ZMod.val_natCast]
      have h1 : i.val % 12 = i.val := Nat.mod_eq_of_lt i.isLt
      have h2 : j.val % 12 = j.val := Nat.mod_eq_of_lt j.isLt
      have h3 : (2 * k.val + (i.val + j.val) % 2) % 12 = 2 * k.val + (i.val + j.val) % 2 := by
        omega
      rw [h1, h2, h3]
    simp_rw [hev, Fin.sum_univ_def]
    exact green0Nat_sum_zero_check
  unfold green0FCC
  rw [← Finset.sum_div, ← Int.cast_sum, h0, Int.cast_zero, zero_div]

private lemma green0FCC_lap_eval (x : FCC12) :
    -lapFCC green0FCC x =
      (green0DiscreteLap (x.1 0).val (x.1 1).val (x.1 2).val : ℝ) / (greenDenom : ℝ) := by
  have hlap : -lapFCC green0FCC x = 12 * green0FCC x - ∑ e : Fin 12, green0FCC (x + fccShiftVec e) := by
    unfold lapFCC divFCC d0FCC
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hshift_nat : ∀ e : Fin 12,
      green0Nat ((x + fccShiftVec e).1 0).val ((x + fccShiftVec e).1 1).val
        ((x + fccShiftVec e).1 2).val =
        green0Nat ((x.1 0).val + (fccShifts12 e 0).val)
          ((x.1 1).val + (fccShifts12 e 1).val)
          ((x.1 2).val + (fccShifts12 e 2).val) := by
    intro e
    have hv : ∀ m : Fin 3, ((x + fccShiftVec e).1 m).val =
        ((x.1 m).val + (fccShifts12 e m).val) % 12 := fun m => by
      change (x.1 m + fccShifts12 e m).val = _
      exact ZMod.val_add (x.1 m) (fccShifts12 e m)
    rw [hv 0, hv 1, hv 2, green0Nat_mod]
  have hshifts_val :
      (∑ e : Fin 12, green0Nat ((x + fccShiftVec e).1 0).val ((x + fccShiftVec e).1 1).val
        ((x + fccShiftVec e).1 2).val) =
        green0ShiftSumNat (x.1 0).val (x.1 1).val (x.1 2).val := by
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
    unfold green0ShiftSumNat
    ring
  rw [hlap]
  unfold green0FCC
  rw [← Finset.sum_div, ← Int.cast_sum, hshifts_val]
  unfold green0DiscreteLap
  push_cast
  ring

private lemma fccEquivNat_zero : fccEquivNat (0, 0, 0) = 0 := by
  ext m
  fin_cases m <;> simp [fccEquivNat, fccSiteNat]

private lemma green0FCC_lap_at (x : FCC12) :
    (1 / 12 : ℝ) * (-lapFCC green0FCC x) =
      if x = 0 then 1 - (1 / 864 : ℝ) else -(1 / 864 : ℝ) := by
  have hx := (fccEquivNat.apply_symm_apply x).symm
  rcases hijk : fccEquivNat.symm x with ⟨i, j, k⟩
  rw [hijk] at hx
  have hx0 : (x.1 0).val = i.val := by
    rw [hx]; simp [fccEquivNat, fccSiteNat, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  have hx1 : (x.1 1).val = j.val := by
    rw [hx]; simp [fccEquivNat, fccSiteNat, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  have hx2 : (x.1 2).val = 2 * k.val + (i.val + j.val) % 2 := by
    rw [hx]; simp only [fccEquivNat, Equiv.coe_fn_mk, fccSiteNat, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ZMod.val_natCast]
    omega
  rw [green0FCC_lap_eval, hx0, hx1, hx2, green0Nat_lap_check i j k]
  have hxeq : (x = 0) ↔ (i = 0 ∧ j = 0 ∧ k = 0) := by
    constructor
    · intro h
      have h0 : fccEquivNat (i, j, k) = fccEquivNat (0, 0, 0) := by
        rw [← hx, h, fccEquivNat_zero]
      have hinj := fccEquivNat.injective h0
      exact ⟨congrArg Prod.fst hinj, congrArg (fun p => p.2.1) hinj, congrArg (fun p => p.2.2) hinj⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rw [hx, fccEquivNat_zero]
  by_cases h0 : x = 0
  · have hijk0 := hxeq.mp h0
    rw [if_pos h0, if_pos hijk0]
    unfold greenDenom
    norm_num
  · have hijk0 : ¬ (i = 0 ∧ j = 0 ∧ k = 0) := fun h => h0 (hxeq.mpr h)
    rw [if_neg h0, if_neg hijk0]
    unfold greenDenom
    norm_num

private lemma green0FCC_max (x : FCC12) (hx_ne : x ≠ 0) :
    green0FCC x < green0FCC 0 := by
  have hx := (fccEquivNat.apply_symm_apply x).symm
  rcases hijk : fccEquivNat.symm x with ⟨i, j, k⟩
  rw [hijk] at hx
  have hijk0 : ¬ (i = 0 ∧ j = 0 ∧ k = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    apply hx_ne
    rw [hx, fccEquivNat_zero]
  have hx0 : (x.1 0).val = i.val := by
    rw [hx]; simp [fccEquivNat, fccSiteNat, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  have hx1 : (x.1 1).val = j.val := by
    rw [hx]; simp [fccEquivNat, fccSiteNat, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  have hx2 : (x.1 2).val = 2 * k.val + (i.val + j.val) % 2 := by
    rw [hx]; simp only [fccEquivNat, Equiv.coe_fn_mk, fccSiteNat, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ZMod.val_natCast]
    omega
  have hlt_int := green0Nat_max_check i j k hijk0
  have h0val : green0Nat ((0 : FCC12).1 0).val ((0 : FCC12).1 1).val ((0 : FCC12).1 2).val =
      (106067118693367229 : ℤ) := by decide +kernel
  unfold green0FCC
  have hd_pos : (0 : ℝ) < (greenDenom : ℝ) := by unfold greenDenom; norm_num
  apply div_lt_div_of_pos_right _ hd_pos
  rw [hx0, hx1, hx2, h0val]
  exact_mod_cast hlt_int

private lemma lapFCC_const_mul (c : ℝ) (φ : FCC12 → ℝ) (x : FCC12) :
    lapFCC (fun y => c * φ y) x = c * lapFCC φ x := by
  unfold lapFCC divFCC d0FCC
  simp only [← mul_sub, ← Finset.mul_sum]

/-- **Theorem 2 (`CRY-083` discrete + `DwellFlip` WEP):** Both the localized `Part5.lean`
core-plus-shell potential `Phi_core_FCC` and the exact `44`-orbit periodic zero-mean Newtonian
Green's potential `Phi_FCC` on `FCC12` (`864` sites), together with exact `DwellFlip` weak-field
static-metric free-fall (mass cancellation). -/
theorem FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall :
    (∀ G M : ℝ,
      (∑ x : FCC12, (-lapFCC (Phi_core_FCC G M) x) = 0) ∧
      -lapFCC (Phi_core_FCC G M) 0 = -12 * G * M ∧
      (∀ e : Fin 12, -lapFCC (Phi_core_FCC G M) (fccShiftVec e) = G * M) ∧
      (∀ x : FCC12, x ≠ 0 → ¬ fccAdj 0 x → -lapFCC (Phi_core_FCC G M) x = 0) ∧
      (∀ φ : FCC12 → ℝ,
        (∀ x, lapFCC φ x = lapFCC (Phi_core_FCC G M) x) →
        ∑ x, φ x = ∑ x, Phi_core_FCC G M x →
        ∀ x, φ x = Phi_core_FCC G M x) ∧
      (0 < G → 0 < M → Phi_core_FCC G M 0 < Phi_core_FCC G M (fccShiftVec 0))) ∧
    ((Fintype.card FCC12 = 864 ∧
      ∑ x : FCC12, green0FCC x = 0 ∧
      (1 / 12 : ℝ) * (-lapFCC green0FCC 0) = 1 - (1 / 864 : ℝ) ∧
      (∀ x : FCC12, x ≠ 0 → (1 / 12 : ℝ) * (-lapFCC green0FCC x) = -(1 / 864 : ℝ)) ∧
      (∀ x : FCC12, x ≠ 0 → green0FCC x < green0FCC 0)) ∧
      (∀ G M : ℝ,
        ∑ x : FCC12, Phi_FCC G M x = 0 ∧
        (1 / 12 : ℝ) * (-lapFCC (Phi_FCC G M) 0) = -(G * M) * (1 - (1 / 864 : ℝ)) ∧
        (∀ x : FCC12, x ≠ 0 → (1 / 12 : ℝ) * (-lapFCC (Phi_FCC G M) x) = G * M / 864) ∧
        (∀ φ : FCC12 → ℝ,
          (∀ x, lapFCC φ x = lapFCC (Phi_FCC G M) x) →
          ∑ x, φ x = 0 →
          ∀ x, φ x = Phi_FCC G M x) ∧
        (0 < G → 0 < M → ∀ x : FCC12, x ≠ 0 → Phi_FCC G M 0 < Phi_FCC G M x))) ∧
    (∀ (m p : ℝ) (Phi : ℝ → ℝ) (x Φ' : ℝ),
      0 < m → 0 < 1 + 2 * Phi x → HasDerivAt Phi Φ' x →
      HasDerivAt (fun u => E_grav m (Phi u) 0) (m * Φ' / Real.sqrt (1 + 2 * Phi x)) x ∧
      (Phi x = 0 → -(1 / m) * (m * Φ' / Real.sqrt (1 + 2 * Phi x)) = -Φ') ∧
      HasDerivAt (fun u => E_grav_sq m (Phi u) p) (2 * m ^ 2 * Φ') x ∧
      -(1 / (2 * m ^ 2)) * (2 * m ^ 2 * Φ') = -Φ') := by
  have hfcc_card : Fintype.card FCC12 = 864 := by
    rw [← Fintype.card_congr fccEquivNat]
    simp [Fintype.card_prod, Fintype.card_fin]
  have hP5 := CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson.2.2.1
  refine ⟨?_, ⟨⟨hfcc_card, green0FCC_sum_zero, ?_, ?_, green0FCC_max⟩, ?_⟩, ?_⟩
  · intro G M
    have hmul : ∀ x : FCC12, -lapFCC (Phi_core_FCC G M) x = -(G * M) * (-lapFCC phiPoint0FCC x) := by
      intro x
      change -lapFCC (fun y => -(G * M) * phiPoint0FCC y) x = _
      rw [lapFCC_const_mul]; ring
    refine ⟨hP5.2.2.1 (Phi_core_FCC G M), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmul, hP5.2.2.2.2.1]; ring
    · intro e; rw [hmul, hP5.2.2.2.2.2.1 e]; ring
    · intro x hx0 hna; rw [hmul, hP5.2.2.2.2.2.2 x hx0 hna]; ring
    · intro φ hlap hsum x
      obtain ⟨c, hc⟩ := hP5.2.2.2.1 φ (Phi_core_FCC G M) hlap
      have hsc : ∑ y : FCC12, (φ y - Phi_core_FCC G M y) = (864 : ℝ) * c := by
        simp_rw [hc, Finset.sum_const, Finset.card_univ, hfcc_card, nsmul_eq_mul]; norm_num
      have hsz : ∑ y : FCC12, (φ y - Phi_core_FCC G M y) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, sub_self]
      have hc0 : c = 0 := by linarith
      have hx := hc x
      rw [hc0, sub_eq_zero] at hx
      exact hx
    · intro hG hM
      have hsh0 : fccShiftVec 0 ≠ 0 := by
        intro h
        have hv : fccShifts12 0 = 0 := congrArg Subtype.val h
        exact absurd hv (by decide)
      unfold Phi_core_FCC phiPoint0FCC
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hsh0]
      nlinarith
  · simpa using green0FCC_lap_at 0
  · intro x hx
    simpa [if_neg hx] using green0FCC_lap_at x
  · intro G M
    have hsum_Phi : ∑ x : FCC12, Phi_FCC G M x = 0 := by
      unfold Phi_FCC
      rw [← Finset.mul_sum, green0FCC_sum_zero, mul_zero]
    have hmul : ∀ x : FCC12,
        (1 / 12 : ℝ) * (-lapFCC (Phi_FCC G M) x) = -(G * M) * ((1 / 12 : ℝ) * (-lapFCC green0FCC x)) := by
      intro x
      change (1 / 12 : ℝ) * (-lapFCC (fun y => -(G * M) * green0FCC y) x) = _
      rw [lapFCC_const_mul]; ring
    refine ⟨hsum_Phi, ?_, ?_, ?_, ?_⟩
    · rw [hmul 0]; simpa using congrArg (fun z => -(G * M) * z) (green0FCC_lap_at 0)
    · intro x hx
      rw [hmul x]
      have hx1 := green0FCC_lap_at x
      rw [if_neg hx] at hx1
      rw [hx1]; ring
    · intro φ hlap hsum x
      obtain ⟨c, hc⟩ := hP5.2.2.2.1 φ (Phi_FCC G M) hlap
      have hsc : ∑ y : FCC12, (φ y - Phi_FCC G M y) = (864 : ℝ) * c := by
        simp_rw [hc, Finset.sum_const, Finset.card_univ, hfcc_card, nsmul_eq_mul]; norm_num
      have hsz : ∑ y : FCC12, (φ y - Phi_FCC G M y) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, hsum_Phi, sub_zero]
      have hc0 : c = 0 := by linarith
      have hx := hc x
      rw [hc0, sub_eq_zero] at hx
      exact hx
    · intro hG hM x hx
      unfold Phi_FCC
      have hgm : 0 < G * M := mul_pos hG hM
      exact mul_lt_mul_of_neg_left (green0FCC_max x hx) (neg_lt_zero.mpr hgm)
  · intro m p Phi x Φ' hm h12 hPhi
    have harg_pos : 0 < m ^ 2 * (1 + 2 * Phi x) + (0 : ℝ) ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hm) h12) (sq_nonneg 0)
    have harg : HasDerivAt (fun u => m ^ 2 * (1 + 2 * Phi u) + (0 : ℝ) ^ 2) (2 * m ^ 2 * Φ') x := by
      have h1 : HasDerivAt (fun u => 1 + 2 * Phi u) (2 * Φ') x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hPhi.const_mul 2)
      have h2 := (h1.const_mul (m ^ 2)).add_const ((0 : ℝ) ^ 2)
      convert h2 using 1
      ring
    have hsqrt := harg.sqrt harg_pos.ne'
    have hR_eq : Real.sqrt (m ^ 2 * (1 + 2 * Phi x) + 0 ^ 2) = m * Real.sqrt (1 + 2 * Phi x) := by
      rw [zero_pow (by norm_num), add_zero, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
    have hR_pos : 0 < Real.sqrt (1 + 2 * Phi x) := Real.sqrt_pos.mpr h12
    have hEg : HasDerivAt (fun u => E_grav m (Phi u) 0) (m * Φ' / Real.sqrt (1 + 2 * Phi x)) x := by
      have hfun : (fun u => Real.sqrt (m ^ 2 * (1 + 2 * Phi u) + (0 : ℝ) ^ 2)) =
          (fun u => E_grav m (Phi u) 0) := rfl
      rw [hfun] at hsqrt
      convert hsqrt using 1
      rw [hR_eq]
      field_simp [hm.ne', hR_pos.ne']
    have hEg_sq : HasDerivAt (fun u => E_grav_sq m (Phi u) p) (2 * m ^ 2 * Φ') x := by
      have h1 : HasDerivAt (fun u => 1 + 2 * Phi u) (2 * Φ') x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hPhi.const_mul 2)
      have h2 := (h1.const_mul (m ^ 2)).add_const (p ^ 2)
      have hfun : (fun u => m ^ 2 * (1 + 2 * Phi u) + p ^ 2) = (fun u => E_grav_sq m (Phi u) p) := rfl
      rw [hfun] at h2
      convert h2 using 1
      ring
    refine ⟨hEg, fun hPhi0 => ?_, hEg_sq, ?_⟩
    · rw [hPhi0]; norm_num; field_simp [hm.ne']
    · field_simp [hm.ne']

/-! ## §3. Gravitational redshift (`CRY-084`), Pound-Rebka weak-field slope, `E_1` tick shares, and `FCC12` clock lapse -/

/-- Exact Schwarzschild gravitational clock lapse `N(r) = sqrt(1 - r_s / r)` for `r > r_s`. -/
noncomputable def lapseSchw (r_s r : ℝ) : ℝ :=
  Real.sqrt (1 - r_s / r)

/-- Exact gravitational frequency ratio `omega_obs / omega_emit = N(r_emit) / N(r_obs)`. -/
noncomputable def zRatio (r_s r_emit r_obs : ℝ) : ℝ :=
  lapseSchw r_s r_emit / lapseSchw r_s r_obs

/-- Exact fractional frequency shift `omega_obs / omega_emit - 1`. -/
noncomputable def zShift (r_s r_emit r_obs : ℝ) : ℝ :=
  zRatio r_s r_emit r_obs - 1

/-- Normalized `E_1` time-like tick share `alpha = N^2 / (1 + N^2)` (paired with `omega = 1 / (1 + N^2)`). -/
noncomputable def e1AlphaShare (N : ℝ) : ℝ :=
  N ^ 2 / (1 + N ^ 2)

/-- Normalized `E_1` spatial tick share `omega = 1 / (1 + N^2)` (`alpha + omega = 1`, `alpha / omega = N^2`). -/
noncomputable def e1OmegaShare (N : ℝ) : ℝ :=
  1 / (1 + N ^ 2)

/-- Weak-field Pound-Rebka clock lapse `sqrt(1 + 2 * eps * phi)`. -/
noncomputable def lapsePR (phi eps : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * eps * phi)

/-- Discrete `FCC12` weak-field clock lapse from `Part5.lean`'s localized potential `Phi_core_FCC`. -/
noncomputable def N_core_FCC (G M : ℝ) (x : FCC12) : ℝ :=
  Real.sqrt (1 + 2 * Phi_core_FCC G M x)

/-- Discrete `FCC12` weak-field clock lapse from the exact periodic Newtonian potential `Phi_FCC`. -/
noncomputable def N_FCC (G M : ℝ) (x : FCC12) : ℝ :=
  Real.sqrt (1 + 2 * Phi_FCC G M x)

/-- **Theorem 3 (`CRY-084` / `STA-037`):** Exact Schwarzschild clock lapse & frequency cocycle
(strict redshift when climbing out `r_emit < r_obs`, strict blueshift when falling in `r_obs < r_emit`),
exact Pound-Rebka weak-field `HasDerivAt` at `eps = 0`, clean-crystal `E_1` tick-rate shares on
`Ground.Storey 1`, `Ground.ceiling 0`, and `Roof.node 0` (zero `Floor/` imports), and discrete `FCC12`
clock redshift for both `N_core_FCC` and `N_FCC`. -/
theorem GravitationalRedshift_Schwarzschild_PoundRebka_E1Tick_And_FCC12Clock :
    (∀ r_s r_emit r_obs : ℝ, 0 < r_s → r_s < r_emit → r_s < r_obs →
      0 < lapseSchw r_s r_emit ∧ 0 < lapseSchw r_s r_obs ∧
      (r_emit < r_obs →
        zRatio r_s r_emit r_obs < 1 ∧ 1 < (zRatio r_s r_emit r_obs)⁻¹ ∧
        zShift r_s r_emit r_obs < 0) ∧
      (r_obs < r_emit →
        1 < zRatio r_s r_emit r_obs ∧ 0 < zShift r_s r_emit r_obs)) ∧
    (∀ r_s r1 r2 r3 : ℝ, 0 ≤ r_s → r_s < r1 → r_s < r2 → r_s < r3 →
      zRatio r_s r1 r2 * zRatio r_s r2 r3 = zRatio r_s r1 r3 ∧ zRatio r_s r1 r1 = 1) ∧
    (∀ r_s r_emit r_obs omega_emit : ℝ,
      0 < r_s → r_s < r_emit → r_emit < r_obs → 0 < omega_emit →
      let omega_obs := omega_emit * zRatio r_s r_emit r_obs
      0 < omega_obs ∧ omega_obs < omega_emit) ∧
    (∀ phi_emit phi_obs : ℝ,
      HasDerivAt (fun eps => lapsePR phi_emit eps / lapsePR phi_obs eps) (phi_emit - phi_obs) 0 ∧
      Tendsto (fun eps => (lapsePR phi_emit eps / lapsePR phi_obs eps - 1) / eps)
        (𝓝[≠] 0) (𝓝 (phi_emit - phi_obs))) ∧
    (((Ground.Storey 1).ncard = 2 ∧
      Roof.node 0 ∈ Ground.Storey 1 ∧ -(Roof.node 0) ∈ Ground.Storey 1 ∧
      Ground.ceiling 0 (Roof.node 0) = 1 ∧ Ground.ceiling 0 (-(Roof.node 0)) = -1) ∧
      (∀ r_s r : ℝ, 0 < r_s → r_s < r →
        let N := lapseSchw r_s r
        e1AlphaShare N + e1OmegaShare N = 1 ∧
        0 < e1AlphaShare N ∧ 0 < e1OmegaShare N ∧
        e1AlphaShare N / e1OmegaShare N = 1 - r_s / r ∧
        e1AlphaShare N < e1OmegaShare N) ∧
      (∀ r_s r1 r2 : ℝ, 0 < r_s → r_s < r1 → r1 < r2 →
        e1AlphaShare (lapseSchw r_s r1) < e1AlphaShare (lapseSchw r_s r2) ∧
        e1OmegaShare (lapseSchw r_s r2) < e1OmegaShare (lapseSchw r_s r1))) ∧
    ((∀ G M : ℝ, 0 < G → 0 < M → 2 * G * M < 1 → ∀ e : Fin 12,
        0 < N_core_FCC G M 0 ∧ 0 < N_core_FCC G M (fccShiftVec e) ∧
        N_core_FCC G M 0 < N_core_FCC G M (fccShiftVec e)) ∧
      (∀ G M : ℝ, 0 < G → 0 < M → 2 * G * M * green0FCC 0 < 1 → ∀ x : FCC12, x ≠ 0 →
        0 < N_FCC G M 0 ∧ 0 < N_FCC G M x ∧ N_FCC G M 0 < N_FCC G M x)) := by
  have hlapse_pos : ∀ r_s r : ℝ, 0 ≤ r_s → r_s < r → 0 < lapseSchw r_s r := by
    intro r_s r hrs hr
    have hrad : 0 < 1 - r_s / r := by
      have : r_s / r < 1 := (div_lt_one (by linarith)).mpr hr
      linarith
    exact Real.sqrt_pos.mpr hrad
  refine ⟨?_, ?_, ?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro r_s r_emit r_obs hrs hre hro
    have he_pos := hlapse_pos r_s r_emit hrs.le hre
    have ho_pos := hlapse_pos r_s r_obs hrs.le hro
    have hz_pos : 0 < zRatio r_s r_emit r_obs := div_pos he_pos ho_pos
    refine ⟨he_pos, ho_pos, ?_, ?_⟩
    · intro hlt
      have hdiv : r_s / r_obs < r_s / r_emit := div_lt_div_of_pos_left hrs (by linarith) hlt
      have hrad_e : 0 ≤ 1 - r_s / r_emit := by
        have : r_s / r_emit < 1 := (div_lt_one (by linarith)).mpr hre
        linarith
      have hl_lt : lapseSchw r_s r_emit < lapseSchw r_s r_obs :=
        Real.sqrt_lt_sqrt hrad_e (by linarith)
      have hz_lt : zRatio r_s r_emit r_obs < 1 := (div_lt_one ho_pos).mpr hl_lt
      have hinv : 1 < (zRatio r_s r_emit r_obs)⁻¹ := by
        rw [inv_eq_one_div]
        exact (one_lt_div hz_pos).mpr hz_lt
      exact ⟨hz_lt, hinv, sub_neg.mpr hz_lt⟩
    · intro hlt
      have hdiv : r_s / r_emit < r_s / r_obs := div_lt_div_of_pos_left hrs (by linarith) hlt
      have hrad_o : 0 ≤ 1 - r_s / r_obs := by
        have : r_s / r_obs < 1 := (div_lt_one (by linarith)).mpr hro
        linarith
      have hl_lt : lapseSchw r_s r_obs < lapseSchw r_s r_emit :=
        Real.sqrt_lt_sqrt hrad_o (by linarith)
      have hz_gt : 1 < zRatio r_s r_emit r_obs := (one_lt_div ho_pos).mpr hl_lt
      exact ⟨hz_gt, sub_pos.mpr hz_gt⟩
  · intro r_s r1 r2 r3 hrs hr1 hr2 hr3
    have hl1 := hlapse_pos r_s r1 hrs hr1
    have hl2 := hlapse_pos r_s r2 hrs hr2
    unfold zRatio
    exact ⟨by field_simp [hl2.ne'], by field_simp [hl1.ne']⟩
  · intro r_s r_emit r_obs omega_emit hrs hre hro hom
    have hobs_gt : r_s < r_obs := lt_trans hre hro
    have he_pos := hlapse_pos r_s r_emit hrs.le hre
    have ho_pos := hlapse_pos r_s r_obs hrs.le hobs_gt
    have hz_pos : 0 < zRatio r_s r_emit r_obs := div_pos he_pos ho_pos
    have hdiv : r_s / r_obs < r_s / r_emit := div_lt_div_of_pos_left hrs (by linarith) hro
    have hrad_e : 0 ≤ 1 - r_s / r_emit := by
      have : r_s / r_emit < 1 := (div_lt_one (by linarith)).mpr hre
      linarith
    have hz_lt : zRatio r_s r_emit r_obs < 1 :=
      (div_lt_one ho_pos).mpr (Real.sqrt_lt_sqrt hrad_e (by linarith))
    dsimp only
    exact ⟨mul_pos hom hz_pos, by nlinarith⟩
  · intro phi_emit phi_obs
    have hd_lap : ∀ phi : ℝ, HasDerivAt (lapsePR phi) phi 0 := by
      intro phi
      have hid0 : HasDerivAt (fun eps : ℝ => eps) 1 0 := hasDerivAt_id 0
      have hlin : HasDerivAt (fun eps : ℝ => 1 + 2 * eps * phi) (2 * phi) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
          ((hid0.const_mul 2).mul_const phi)
        refine h.congr_deriv ?_
        ring
      have hsq := hlin.sqrt (by norm_num : (1 : ℝ) + 2 * 0 * phi ≠ 0)
      have hfun : (fun eps => Real.sqrt (1 + 2 * eps * phi)) = lapsePR phi := rfl
      rw [hfun] at hsq
      refine hsq.congr_deriv ?_
      norm_num
    have hq := (hd_lap phi_emit).fun_div (hd_lap phi_obs)
      (by unfold lapsePR; norm_num : lapsePR phi_obs 0 ≠ 0)
    have hd : HasDerivAt (fun eps => lapsePR phi_emit eps / lapsePR phi_obs eps)
        (phi_emit - phi_obs) 0 := by
      convert hq using 1
      unfold lapsePR; norm_num
    have hslope := hd.tendsto_slope_zero
    have hslope_eq : (fun t : ℝ => t⁻¹ • (lapsePR phi_emit (0 + t) / lapsePR phi_obs (0 + t) -
        lapsePR phi_emit 0 / lapsePR phi_obs 0)) =
        (fun eps => (lapsePR phi_emit eps / lapsePR phi_obs eps - 1) / eps) := by
      funext eps
      rw [zero_add, smul_eq_mul, inv_mul_eq_div]
      have h0 : lapsePR phi_emit 0 / lapsePR phi_obs 0 = 1 := by
        unfold lapsePR; norm_num
      rw [h0]
    rw [hslope_eq] at hslope
    exact ⟨hd, hslope⟩
  · exact Ground.chain.2.2.2.1 1 (by decide)
  · refine ⟨Roof.node_isRoot 0, fun j hj => ?_⟩
    have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
    exact Pi.single_eq_of_ne hj0 _
  · refine ⟨(Roof.node_isRoot 0).neg (by decide : ∀ i, E8 i i = 2), fun j hj => ?_⟩
    have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
    simp only [Pi.neg_apply, Roof.node, Pi.single_eq_of_ne hj0, neg_zero]
  · decide
  · decide
  · intro r_s r hrs hr
    have hrad_pos : 0 < 1 - r_s / r := by
      have : r_s / r < 1 := (div_lt_one (by linarith)).mpr hr
      linarith
    have hN_sq : lapseSchw r_s r ^ 2 = 1 - r_s / r := Real.sq_sqrt hrad_pos.le
    have hN_sq_pos : 0 < lapseSchw r_s r ^ 2 := by rw [hN_sq]; exact hrad_pos
    have hden_pos : 0 < 1 + lapseSchw r_s r ^ 2 := by positivity
    have hrs_div : 0 < r_s / r := div_pos hrs (by linarith)
    unfold e1AlphaShare e1OmegaShare
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hden_pos.ne']; ring
    · exact div_pos hN_sq_pos hden_pos
    · exact one_div_pos.mpr hden_pos
    · rw [hN_sq]; field_simp [hden_pos.ne']
    · apply div_lt_div_of_pos_right _ hden_pos
      linarith [hN_sq]
  · intro r_s r1 r2 hrs hr1 hr12
    have hr2 : r_s < r2 := lt_trans hr1 hr12
    have hrad1 : 0 < 1 - r_s / r1 := by
      have : r_s / r1 < 1 := (div_lt_one (by linarith)).mpr hr1
      linarith
    have hrad2 : 0 < 1 - r_s / r2 := by
      have : r_s / r2 < 1 := (div_lt_one (by linarith)).mpr hr2
      linarith
    have hN1_sq : lapseSchw r_s r1 ^ 2 = 1 - r_s / r1 := Real.sq_sqrt hrad1.le
    have hN2_sq : lapseSchw r_s r2 ^ 2 = 1 - r_s / r2 := Real.sq_sqrt hrad2.le
    have hdiv : r_s / r2 < r_s / r1 := div_lt_div_of_pos_left hrs (by linarith) hr12
    have hsq_lt : lapseSchw r_s r1 ^ 2 < lapseSchw r_s r2 ^ 2 := by linarith
    have hd1 : 0 < 1 + lapseSchw r_s r1 ^ 2 := by positivity
    have hd2 : 0 < 1 + lapseSchw r_s r2 ^ 2 := by positivity
    have hom : e1OmegaShare (lapseSchw r_s r2) < e1OmegaShare (lapseSchw r_s r1) := by
      unfold e1OmegaShare
      exact one_div_lt_one_div_of_lt hd1 (by linarith)
    have ha : e1AlphaShare (lapseSchw r_s r1) < e1AlphaShare (lapseSchw r_s r2) := by
      have ha1 : e1AlphaShare (lapseSchw r_s r1) = 1 - e1OmegaShare (lapseSchw r_s r1) := by
        unfold e1AlphaShare e1OmegaShare; field_simp [hd1.ne']; ring
      have ha2 : e1AlphaShare (lapseSchw r_s r2) = 1 - e1OmegaShare (lapseSchw r_s r2) := by
        unfold e1AlphaShare e1OmegaShare; field_simp [hd2.ne']; ring
      linarith
    exact ⟨ha, hom⟩
  · intro G M hG hM h2GM e
    have hsh_ne : fccShiftVec e ≠ 0 := by
      intro h
      have hv : fccShifts12 e = 0 := congrArg Subtype.val h
      fin_cases e <;> exact absurd hv (by decide)
    have h0_arg : 1 + 2 * Phi_core_FCC G M 0 = 1 - 2 * G * M := by
      unfold Phi_core_FCC phiPoint0FCC
      rw [Pi.single_eq_same]; ring
    have he_arg : 1 + 2 * Phi_core_FCC G M (fccShiftVec e) = 1 := by
      unfold Phi_core_FCC phiPoint0FCC
      rw [Pi.single_eq_of_ne hsh_ne]; ring
    have h0_pos : 0 < 1 + 2 * Phi_core_FCC G M 0 := by linarith
    have he_pos : 0 < 1 + 2 * Phi_core_FCC G M (fccShiftVec e) := by linarith
    have hgm : 0 < 2 * G * M := by nlinarith
    unfold N_core_FCC
    refine ⟨Real.sqrt_pos.mpr h0_pos, Real.sqrt_pos.mpr he_pos, ?_⟩
    exact Real.sqrt_lt_sqrt h0_pos.le (by linarith)
  · intro G M hG hM h2GM x hx
    have h0_arg : 1 + 2 * Phi_FCC G M 0 = 1 - 2 * G * M * green0FCC 0 := by
      unfold Phi_FCC; ring
    have hx_arg : 1 + 2 * Phi_FCC G M x = 1 - 2 * G * M * green0FCC x := by
      unfold Phi_FCC; ring
    have h0_pos : 0 < 1 + 2 * Phi_FCC G M 0 := by linarith
    have hgm : 0 < 2 * G * M := by nlinarith
    have hlt_g : green0FCC x < green0FCC 0 := green0FCC_max x hx
    have hlt_arg : 1 + 2 * Phi_FCC G M 0 < 1 + 2 * Phi_FCC G M x := by
      rw [h0_arg, hx_arg]; nlinarith
    have hx_pos : 0 < 1 + 2 * Phi_FCC G M x := lt_trans h0_pos hlt_arg
    unfold N_FCC
    exact ⟨Real.sqrt_pos.mpr h0_pos, Real.sqrt_pos.mpr hx_pos,
      Real.sqrt_lt_sqrt h0_pos.le hlt_arg⟩

/-! ## §4. Combined clean-crystal headline theorem (`CRY-083`, `CRY-084`) -/

/-- **Headline Theorem (`CRY-083` + `CRY-084`):** Newtonian inverse-square gravity, Gauss flux,
`3D` harmonicity, Kepler's 3rd Law & `L`/`A_LRL` conservation, `FCC12` (`864`-site) periodic
Poisson gravity (`Phi_core_FCC` & exact `44`-orbit `Phi_FCC`), `DwellFlip` WEP free-fall, and
Schwarzschild / Pound-Rebka / `E_1`-tick-share / `FCC12` gravitational redshift in one
clean-crystal statement. -/
theorem NewtonGravity_InverseSquareKeplerLRL_FCC12Poisson_And_GravitationalRedshift :
    (∀ G M r : ℝ, 0 < G → 0 < M → 0 < r →
      HasDerivAt (Phi_N G M) (g_N G M r) r ∧
      (-2 * G * M / r ^ 3) + (2 / r) * g_N G M r = 0 ∧
      -(4 * Real.pi * r ^ 2 * g_N G M r) = -(4 * Real.pi * G * M)) ∧
    (∀ (G M : ℝ) (r v a : ℝ → Fin 3 → ℝ),
      (∀ t i, HasDerivAt (fun s => r s i) (v t i) t) →
      (∀ t i, HasDerivAt (fun s => v s i) (a t i) t) →
      (∀ t, rNorm3 (r t) ≠ 0) →
      (∀ t i, a t i = -(G * M / rNorm3 (r t) ^ 3) * r t i) →
      ∀ t : ℝ,
        E_orb G M r v t = E_orb G M r v 0 ∧
        L_orb r v t = L_orb r v 0 ∧
        (∀ i : Fin 3, A_LRL G M r v t i = A_LRL G M r v 0 i) ∧
        dot3R (r t) (A_LRL G M r v t) = dot3R (L_orb r v t) (L_orb r v t) - G * M * rNorm3 (r t)) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      ∑ x : FCC12, Phi_FCC G M x = 0 ∧
      (1 / 12 : ℝ) * (-lapFCC (Phi_FCC G M) 0) = -(G * M) * (1 - (1 / 864 : ℝ)) ∧
      (∀ x : FCC12, x ≠ 0 → (1 / 12 : ℝ) * (-lapFCC (Phi_FCC G M) x) = G * M / 864) ∧
      (∀ x : FCC12, x ≠ 0 → Phi_FCC G M 0 < Phi_FCC G M x)) ∧
    ((∀ r_s r_emit r_obs : ℝ, 0 < r_s → r_s < r_emit → r_emit < r_obs →
        zRatio r_s r_emit r_obs < 1 ∧ zShift r_s r_emit r_obs < 0) ∧
      (∀ phi_emit phi_obs : ℝ,
        HasDerivAt (fun eps => lapsePR phi_emit eps / lapsePR phi_obs eps) (phi_emit - phi_obs) 0) ∧
      (Ground.Storey 1).ncard = 2 ∧
      (∀ r_s r : ℝ, 0 < r_s → r_s < r →
        e1AlphaShare (lapseSchw r_s r) + e1OmegaShare (lapseSchw r_s r) = 1 ∧
        e1AlphaShare (lapseSchw r_s r) / e1OmegaShare (lapseSchw r_s r) = 1 - r_s / r) ∧
      (∀ G M : ℝ, 0 < G → 0 < M → 2 * G * M * green0FCC 0 < 1 → ∀ x : FCC12, x ≠ 0 →
        N_FCC G M 0 < N_FCC G M x)) := by
  have h1 := NewtonGravity_InverseSquare_Gauss_KeplerLRL_And_WEP
  have h2 := FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall
  have h3 := GravitationalRedshift_Schwarzschild_PoundRebka_E1Tick_And_FCC12Clock
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, h3.2.2.2.2.1.1.1, ?_, ?_⟩⟩
  · intro G M r _hG _hM hr
    have h1a := h1.1 G M r 1 hr one_pos
    exact ⟨h1a.2.2.1, h1a.2.2.2.2.1, h1a.2.2.2.2.2.2⟩
  · intro G M r v a hrv hva hr0 hkepler t
    have hk := h1.2.2.2 G M r v a hrv hva hr0 hkepler t
    exact ⟨hk.1, hk.2.1, hk.2.2.2.1, hk.2.2.2.2⟩
  · intro G M hG hM
    have h2p := h2.2.1.2 G M
    exact ⟨h2p.1, h2p.2.1, h2p.2.2.1, h2p.2.2.2.2 hG hM⟩
  · intro r_s r_emit r_obs hrs hre hlt
    have hz := (h3.1 r_s r_emit r_obs hrs hre (lt_trans hre hlt)).2.2.1 hlt
    exact ⟨hz.1, hz.2.2⟩
  · intro phi_emit phi_obs
    exact (h3.2.2.2.1 phi_emit phi_obs).1
  · intro r_s r hrs hr
    have he := h3.2.2.2.2.1.2.1 r_s r hrs hr
    exact ⟨he.1, he.2.2.2.1⟩
  · intro G M hG hM h2GM x hx
    exact (h3.2.2.2.2.2.2 G M hG hM h2GM x hx).2.2

#print axioms NewtonGravity_InverseSquare_Gauss_KeplerLRL_And_WEP
#print axioms FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall
#print axioms GravitationalRedshift_Schwarzschild_PoundRebka_E1Tick_And_FCC12Clock

end Reached.NewtonAndRedshift

#print axioms Reached.NewtonAndRedshift.NewtonGravity_InverseSquareKeplerLRL_FCC12Poisson_And_GravitationalRedshift
