import Mathlib
import Physics.SpaceTime.Core
import Reached.SpecialRelativity
import Reached.CoulombAndPeierls
import Reached.DiscreteMaxwellFCC
import Reached.NewtonAndRedshift
import Reached.UnruhEffect
import Reached.SchwarzschildAndEinstein
import Reached.QuaternionicE1GravityAndHorizonWalk
import Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
import Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

/-!
# Kerr `4 x 4` Vacuum Einstein Equations, Non-Diagonal Birkhoff Reduction & Time-Gauge Pullback, and Lense-Thirring ODE + Quaternionic `E_1` Spin Transport

**Records:** CRY-073, CRY-146, CRY-148, CRY-497
**Shows:**
- **Section 1 (`CRY-148`: Complete Closure of Birkhoff's Theorem):**
- Public `HasDerivAt` partial derivatives for ALL `16` entries of `gSphTD4` wrt `(t, r, theta, phi)` (`64` derivatives) matching `dgSphTD4`, and for ALL `64` Christoffel symbols `gammaSphTD4` wrt `(t, r, theta, phi)` (`256` derivatives total) matching `dgammaSphTD4`.
- Explicit `tauTimeGauge` coordinate reparametrization (`HasDerivAt (tauTimeGauge f) (exp (f t)) t` for continuous `f`) and `4 x 4` orientation-preserving Jacobian `jacTimeGauge` (`det = exp(f t) > 0`), proving the exact tensor pullback identity to time-gauged Schwarzschild and wiring `HasDerivAt f (f' t) t`,.
- General non-diagonal spherically symmetric areal metric `gSphGen4 A B C r theta` (`g_{tr} = B != 0`) and unit-determinant shear Jacobian `jacDiagSph A B` (`det = 1`), proving exact diagonalization and Lorentzian signature implication (`A < 0`, `A * C - B^2 < 0` forces `0 < -A` and `0 < C - B^2 / A`) to `gSphTD4 (exp(2.
- Non-vacuous exterior Birkhoff uniqueness on `r > r_0 >= 0` together with an explicit positive-mass Schwarzschild witness (`G > 0, M > 0, r_0 = 2 G M > 0, C = 2 G M > 0`).
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/KerrVacuumBirkhoffGaugeAndLenseThirring] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ClassicGRKerrRNBirkhoffAndPlanckLocking, Reached/KerrVacuumBirkhoffGaugeAndLenseThirring] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Reached.KerrVacuumBirkhoffGaugeAndLenseThirring

open Matrix BigOperators Filter Topology MeasureTheory Set
open Physics.SpaceTime Physics.Particles
open Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

/-! ## §0. Finite-Index, Calculus, & Lattice Helpers -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma const_all_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f 0 x) (x y : ℝ) : f x = f y := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  rcases le_total y x with hle | hle
  · exact constant_of_has_deriv_right_zero hcont.continuousOn
      (fun z _ => (hf z).hasDerivWithinAt) x ⟨hle, le_rfl⟩
  · exact (constant_of_has_deriv_right_zero hcont.continuousOn
      (fun z _ => (hf z).hasDerivWithinAt) y ⟨hle, le_rfl⟩).symm

private lemma rNorm3_sq {x : Fin 3 → ℝ} :
    NewtonAndRedshift.rNorm3 x ^ 2 = Core.dot3R x x := by
  apply Real.sq_sqrt
  unfold Core.dot3R
  rw [Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma dot3R_self_pos {x : Fin 3 → ℝ} (hx : NewtonAndRedshift.rNorm3 x ≠ 0) :
    0 < Core.dot3R x x := by
  rw [← rNorm3_sq]
  exact sq_pos_of_ne_zero hx

private lemma hasDerivAt_dot3R_pair {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (f' i) t)
    (hg : ∀ i : Fin 3, HasDerivAt (fun s => g s i) (g' i) t) :
    HasDerivAt (fun s => Core.dot3R (f s) (g s)) (Core.dot3R f' (g t) + Core.dot3R (f t) g') t := by
  have h0 := (hf 0).fun_mul (hg 0)
  have h1 := (hf 1).fun_mul (hg 1)
  have h2 := (hf 2).fun_mul (hg 2)
  have hsum := (h0.fun_add h1).fun_add h2
  have hfun : (fun s => Core.dot3R (f s) (g s)) =
      (fun s => (f s 0 * g s 0 + f s 1 * g s 1) + f s 2 * g s 2) := by
    funext s; unfold Core.dot3R; rw [Fin.sum_univ_three]
  have hval : (f' 0 * g t 0 + f t 0 * g' 0 + (f' 1 * g t 1 + f t 1 * g' 1)) +
      (f' 2 * g t 2 + f t 2 * g' 2) = Core.dot3R f' (g t) + Core.dot3R (f t) g' := by
    unfold Core.dot3R; simp only [Fin.sum_univ_three]; ring
  rw [hfun, ← hval]
  exact hsum

private lemma det_fin4_kerr {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
        - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
        + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
        - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
        - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
        - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
        + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  have hs : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  have h0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by ext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by ext i; fin_cases i <;> rfl
  have h3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by ext i; fin_cases i <;> rfl
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs, h0, h1, h2, h3,
    hv0, hv1, hv2, hv3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ## §1. Complete Closure of Birkhoff's Theorem (`CRY-148`) -/

/-- Time-reparametrization coordinate map `tau(t) = int_0^t exp(f(s)) ds`. -/
noncomputable def tauTimeGauge (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (f s)

/-- `4 x 4` coordinate-change Jacobian `diag(exp(f), 1, 1, 1)` for `d tau / dt = exp(f(t))`. -/
noncomputable def jacTimeGauge (fval : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.exp fval, 1, 1, 1]

/-- Inverse `4 x 4` time-reparametrization Jacobian `diag(exp(-f), 1, 1, 1)`. -/
noncomputable def jacTimeGaugeInv (fval : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.exp (-fval), 1, 1, 1]

/-- General non-diagonal `4 x 4` spherically symmetric metric in areal coordinates `(t, r, theta, phi)`
with arbitrary off-diagonal `g_{tr} = g_{rt} = B`. -/
noncomputable def gSphGen4 (A B C r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A, B, 0, 0;
     B, C, 0, 0;
     0, 0, r ^ 2, 0;
     0, 0, 0, r ^ 2 * Real.sin θ ^ 2]

/-- Unit-determinant shear Jacobian eliminating `g_{tr} = B` when `A != 0`. -/
noncomputable def jacDiagSph (A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -B / A, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Public `HasDerivAt` of all `16` entries of `gSphTD4 (exp(2 alpha)) (exp(2 beta)) r theta`
wrt `t`, `r`, `theta`, and `phi` matching `dgSphTD4`. -/
theorem gSphTD4_hasDerivAt_all
    (α β α_t α_r β_t β_r : ℝ → ℝ → ℝ) (t r θ φ : ℝ)
    (hαt : HasDerivAt (fun s => α s r) (α_t t r) t)
    (hβt : HasDerivAt (fun s => β s r) (β_t t r) t)
    (hαr : HasDerivAt (fun ρ => α t ρ) (α_r t r) r)
    (hβr : HasDerivAt (fun ρ => β t ρ) (β_r t r) r) :
    let e2a := Real.exp (2 * α t r)
    let e2b := Real.exp (2 * β t r)
    let dg := dgSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ
    (∀ mu nu : Fin 4,
      HasDerivAt (fun s => gSphTD4 (Real.exp (2 * α s r)) (Real.exp (2 * β s r)) r θ mu nu)
        (dg 0 mu nu) t) ∧
    (∀ mu nu : Fin 4,
      HasDerivAt (fun ρ => gSphTD4 (Real.exp (2 * α t ρ)) (Real.exp (2 * β t ρ)) ρ θ mu nu)
        (dg 1 mu nu) r) ∧
    (∀ mu nu : Fin 4,
      HasDerivAt (fun th => gSphTD4 e2a e2b r th mu nu) (dg 2 mu nu) θ) ∧
    (∀ mu nu : Fin 4,
      HasDerivAt (fun _ => gSphTD4 e2a e2b r θ mu nu) (dg 3 mu nu) φ) := by
  intro e2a e2b dg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro mu nu
    have he2a : HasDerivAt (fun s => Real.exp (2 * α s r)) (2 * α_t t r * e2a) t :=
      ((hαt.const_mul 2).exp).congr_deriv (by dsimp [e2a]; ring)
    have he2b : HasDerivAt (fun s => Real.exp (2 * β s r)) (2 * β_t t r * e2b) t :=
      ((hβt.const_mul 2).exp).congr_deriv (by dsimp [e2b]; ring)
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [gSphTD4, dgSphTD4, dg, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;>
      first
      | exact hasDerivAt_const t _
      | exact he2a.fun_neg.congr_deriv (by ring)
      | exact he2b.congr_deriv (by ring)
  · intro mu nu
    have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
    have he2a : HasDerivAt (fun ρ => Real.exp (2 * α t ρ)) (2 * α_r t r * e2a) r :=
      ((hαr.const_mul 2).exp).congr_deriv (by dsimp [e2a]; ring)
    have he2b : HasDerivAt (fun ρ => Real.exp (2 * β t ρ)) (2 * β_r t r * e2b) r :=
      ((hβr.const_mul 2).exp).congr_deriv (by dsimp [e2b]; ring)
    have hr2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * r) r :=
      (hid.fun_pow 2).congr_deriv (by simp [Nat.cast_ofNat])
    have hrs2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 * Real.sin θ ^ 2) (2 * r * Real.sin θ ^ 2) r := by
      simpa using hr2.mul_const (Real.sin θ ^ 2)
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [gSphTD4, dgSphTD4, dg, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;>
      first
      | exact hasDerivAt_const r _
      | exact he2a.fun_neg.congr_deriv (by ring)
      | exact he2b.congr_deriv (by ring)
      | exact hr2
      | exact hrs2.congr_deriv (by ring)
  · intro mu nu
    have hid : HasDerivAt (fun th : ℝ => th) 1 θ := hasDerivAt_id' θ
    have hsin2 : HasDerivAt (fun th => r ^ 2 * Real.sin th ^ 2)
        (2 * r ^ 2 * Real.sin θ * Real.cos θ) θ := by
      have hs2 := (hid.sin.fun_pow 2).const_mul (r ^ 2)
      refine hs2.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [gSphTD4, dgSphTD4, dg, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;>
      first
      | exact hasDerivAt_const θ _
      | exact hsin2
  · intro mu nu
    have h0 : dg 3 mu nu = 0 := by simp [dg, dgSphTD4]
    rw [h0]
    exact hasDerivAt_const φ _

private lemma gammaSphTD4_hasDerivAt_t
    {α β α_t α_r β_t β_r α_tt α_tr β_tt β_tr : ℝ → ℝ → ℝ}
    {t r θ : ℝ}
    (hαt : HasDerivAt (fun s => α s r) (α_t t r) t)
    (hαtt : HasDerivAt (fun s => α_t s r) (α_tt t r) t)
    (hαtr : HasDerivAt (fun s => α_r s r) (α_tr t r) t)
    (hβt : HasDerivAt (fun s => β s r) (β_t t r) t)
    (hβtt : HasDerivAt (fun s => β_t s r) (β_tt t r) t)
    (hβtr : HasDerivAt (fun s => β_r s r) (β_tr t r) t)
    (lam mu nu : Fin 4) :
    HasDerivAt
      (fun s => gammaSphTD4 (Real.exp (2 * α s r)) (Real.exp (2 * β s r))
        (α_t s r) (α_r s r) (β_t s r) (β_r s r) r θ lam mu nu)
      (dgammaSphTD4 (Real.exp (2 * α t r)) (Real.exp (2 * β t r))
        (α_t t r) (α_r t r) (β_t t r) (β_r t r)
        (α_tt t r) (α_tr t r) 0 (β_tt t r) (β_tr t r) 0 r θ 0 lam mu nu) t := by
  have he2a : HasDerivAt (fun s => Real.exp (2 * α s r))
      (2 * α_t t r * Real.exp (2 * α t r)) t :=
    ((hαt.const_mul 2).exp).congr_deriv (by ring)
  have he2b : HasDerivAt (fun s => Real.exp (2 * β s r))
      (2 * β_t t r * Real.exp (2 * β t r)) t :=
    ((hβt.const_mul 2).exp).congr_deriv (by ring)
  have ha_ne : Real.exp (2 * α t r) ≠ 0 := Real.exp_ne_zero _
  have hb_ne : Real.exp (2 * β t r) ≠ 0 := Real.exp_ne_zero _
  have h011 : HasDerivAt
      (fun s => β_t s r * Real.exp (2 * β s r) / Real.exp (2 * α s r))
      ((Real.exp (2 * β t r) / Real.exp (2 * α t r)) *
        (β_tt t r + 2 * β_t t r * (β_t t r - α_t t r))) t := by
    have hq := (hβtt.fun_mul he2b).fun_div he2a ha_ne
    refine hq.congr_deriv ?_
    field_simp [ha_ne]; ring
  have h100 : HasDerivAt
      (fun s => α_r s r * Real.exp (2 * α s r) / Real.exp (2 * β s r))
      ((Real.exp (2 * α t r) / Real.exp (2 * β t r)) *
        (α_tr t r + 2 * α_r t r * (α_t t r - β_t t r))) t := by
    have hq := (hαtr.fun_mul he2a).fun_div he2b hb_ne
    refine hq.congr_deriv ?_
    field_simp [hb_ne]; ring
  have h122 : HasDerivAt (fun s => -r / Real.exp (2 * β s r))
      (2 * β_t t r * r / Real.exp (2 * β t r)) t := by
    have hq := (hasDerivAt_const t (-r)).fun_div he2b hb_ne
    refine hq.congr_deriv ?_
    field_simp [hb_ne]; ring
  have h133 : HasDerivAt (fun s => -r * Real.sin θ ^ 2 / Real.exp (2 * β s r))
      (2 * β_t t r * r * Real.sin θ ^ 2 / Real.exp (2 * β t r)) t := by
    have hq := (hasDerivAt_const t (-r * Real.sin θ ^ 2)).fun_div he2b hb_ne
    refine hq.congr_deriv ?_
    field_simp [hb_ne]; ring
  rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp only [gammaSphTD4, dgammaSphTD4] <;>
    first
    | exact hasDerivAt_const t _
    | exact hαtt
    | exact hαtr
    | exact h011
    | exact h100
    | exact hβtt
    | exact hβtr
    | exact h122
    | exact h133

private lemma gammaSphTD4_hasDerivAt_r
    {α β α_t α_r β_t β_r α_tr α_rr β_tr β_rr : ℝ → ℝ → ℝ}
    {t r θ : ℝ} (hr : r ≠ 0)
    (hαr : HasDerivAt (fun ρ => α t ρ) (α_r t r) r)
    (hαtr : HasDerivAt (fun ρ => α_t t ρ) (α_tr t r) r)
    (hαrr : HasDerivAt (fun ρ => α_r t ρ) (α_rr t r) r)
    (hβr : HasDerivAt (fun ρ => β t ρ) (β_r t r) r)
    (hβtr : HasDerivAt (fun ρ => β_t t ρ) (β_tr t r) r)
    (hβrr : HasDerivAt (fun ρ => β_r t ρ) (β_rr t r) r)
    (lam mu nu : Fin 4) :
    HasDerivAt
      (fun ρ => gammaSphTD4 (Real.exp (2 * α t ρ)) (Real.exp (2 * β t ρ))
        (α_t t ρ) (α_r t ρ) (β_t t ρ) (β_r t ρ) ρ θ lam mu nu)
      (dgammaSphTD4 (Real.exp (2 * α t r)) (Real.exp (2 * β t r))
        (α_t t r) (α_r t r) (β_t t r) (β_r t r)
        0 (α_tr t r) (α_rr t r) 0 (β_tr t r) (β_rr t r) r θ 1 lam mu nu) r := by
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have he2a : HasDerivAt (fun ρ => Real.exp (2 * α t ρ))
      (2 * α_r t r * Real.exp (2 * α t r)) r :=
    ((hαr.const_mul 2).exp).congr_deriv (by ring)
  have he2b : HasDerivAt (fun ρ => Real.exp (2 * β t ρ))
      (2 * β_r t r * Real.exp (2 * β t r)) r :=
    ((hβr.const_mul 2).exp).congr_deriv (by ring)
  have ha_ne : Real.exp (2 * α t r) ≠ 0 := Real.exp_ne_zero _
  have hb_ne : Real.exp (2 * β t r) ≠ 0 := Real.exp_ne_zero _
  have h011 : HasDerivAt
      (fun ρ => β_t t ρ * Real.exp (2 * β t ρ) / Real.exp (2 * α t ρ))
      ((Real.exp (2 * β t r) / Real.exp (2 * α t r)) *
        (β_tr t r + 2 * β_t t r * (β_r t r - α_r t r))) r := by
    have hq := (hβtr.fun_mul he2b).fun_div he2a ha_ne
    refine hq.congr_deriv ?_
    field_simp [ha_ne]; ring
  have h100 : HasDerivAt
      (fun ρ => α_r t ρ * Real.exp (2 * α t ρ) / Real.exp (2 * β t ρ))
      ((Real.exp (2 * α t r) / Real.exp (2 * β t r)) *
        (α_rr t r + 2 * α_r t r * (α_r t r - β_r t r))) r := by
    have hq := (hαrr.fun_mul he2a).fun_div he2b hb_ne
    refine hq.congr_deriv ?_
    field_simp [hb_ne]; ring
  have h122 : HasDerivAt (fun ρ => -ρ / Real.exp (2 * β t ρ))
      ((2 * β_r t r * r - 1) / Real.exp (2 * β t r)) r := by
    have hq := hid.fun_neg.fun_div he2b hb_ne
    refine hq.congr_deriv ?_
    field_simp [hb_ne]; ring
  have h133 : HasDerivAt (fun ρ => -ρ * Real.sin θ ^ 2 / Real.exp (2 * β t ρ))
      ((2 * β_r t r * r - 1) * Real.sin θ ^ 2 / Real.exp (2 * β t r)) r := by
    have hnum := hid.fun_neg.mul_const (Real.sin θ ^ 2)
    have hq := hnum.fun_div he2b hb_ne
    refine hq.congr_deriv ?_
    field_simp [hb_ne]; ring
  have hinvr : HasDerivAt (fun ρ : ℝ => 1 / ρ) (-(1 / r ^ 2)) r := by
    have hq := (hasDerivAt_const r (1 : ℝ)).fun_div hid hr
    refine hq.congr_deriv ?_
    ring
  rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp only [gammaSphTD4, dgammaSphTD4] <;>
    first
    | exact hasDerivAt_const r _
    | exact hαtr
    | exact hαrr
    | exact h011
    | exact h100
    | exact hβtr
    | exact hβrr
    | exact h122
    | exact h133
    | exact hinvr

private lemma gammaSphTD4_hasDerivAt_th {e2a e2b ar r θ : ℝ}
    (hs : Real.sin θ ≠ 0) (lam mu nu : Fin 4) :
    HasDerivAt
      (fun th => gammaSphTD4 e2a e2b 0 ar 0 0 r th lam mu nu)
      (dgammaSphTD4 e2a e2b 0 ar 0 0 0 0 0 0 0 0 r θ 2 lam mu nu) θ := by
  have hid : HasDerivAt (fun th : ℝ => th) 1 θ := hasDerivAt_id' θ
  have h133 : HasDerivAt (fun th => -r * Real.sin th ^ 2 / e2b)
      (-2 * r * Real.sin θ * Real.cos θ / e2b) θ := by
    have hs2 := (hid.sin.fun_pow 2).const_mul (-r)
    have hq := hs2.div_const e2b
    refine hq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h233 : HasDerivAt (fun th => -Real.sin th * Real.cos th)
      (Real.sin θ ^ 2 - Real.cos θ ^ 2) θ := by
    have h := (hid.sin.fun_neg).fun_mul hid.cos
    refine h.congr_deriv ?_; ring
  have h323 : HasDerivAt (fun th => Real.cos th / Real.sin th) (-(1 / Real.sin θ ^ 2)) θ := by
    have hq := hid.cos.fun_div hid.sin hs
    refine hq.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hs]
    linarith
  rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp only [gammaSphTD4, dgammaSphTD4, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
    first
    | exact hasDerivAt_const θ _
    | exact h133
    | exact h233
    | exact h323

private lemma gammaSphTD4_hasDerivAt_th_full (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (hs : Real.sin θ ≠ 0) (lam mu nu : Fin 4) :
    HasDerivAt
      (fun th => gammaSphTD4 e2a e2b a_t ar bt br r th lam mu nu)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ 2 lam mu nu) θ := by
  have h := gammaSphTD4_hasDerivAt_th (e2a := e2a) (e2b := e2b) (ar := ar) (r := r) (θ := θ) hs lam mu nu
  rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp [gammaSphTD4, dgammaSphTD4, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h ⊢ <;>
    first
    | exact hasDerivAt_const θ _
    | exact h

/-- Public `HasDerivAt` of ALL `64` Christoffel symbols `gammaSphTD4` wrt ALL `4` coordinates
`(t, r, theta, phi)` (`256` partial derivatives total) matching `dgammaSphTD4`. -/
theorem gammaSphTD4_hasDerivAt_all
    (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr : ℝ → ℝ → ℝ)
    (t r θ φ : ℝ) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0)
    (hαt : HasDerivAt (fun s => α s r) (α_t t r) t)
    (hαtt : HasDerivAt (fun s => α_t s r) (α_tt t r) t)
    (hαtr_t : HasDerivAt (fun s => α_r s r) (α_tr t r) t)
    (hβt : HasDerivAt (fun s => β s r) (β_t t r) t)
    (hβtt : HasDerivAt (fun s => β_t s r) (β_tt t r) t)
    (hβtr_t : HasDerivAt (fun s => β_r s r) (β_tr t r) t)
    (hαr : HasDerivAt (fun ρ => α t ρ) (α_r t r) r)
    (hαtr_r : HasDerivAt (fun ρ => α_t t ρ) (α_tr t r) r)
    (hαrr : HasDerivAt (fun ρ => α_r t ρ) (α_rr t r) r)
    (hβr : HasDerivAt (fun ρ => β t ρ) (β_r t r) r)
    (hβtr_r : HasDerivAt (fun ρ => β_t t ρ) (β_tr t r) r)
    (hβrr : HasDerivAt (fun ρ => β_r t ρ) (β_rr t r) r) :
    let e2a := Real.exp (2 * α t r)
    let e2b := Real.exp (2 * β t r)
    let dgam := dgammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
      (α_tt t r) (α_tr t r) (α_rr t r) (β_tt t r) (β_tr t r) (β_rr t r) r θ
    (∀ lam mu nu : Fin 4,
      HasDerivAt
        (fun s => gammaSphTD4 (Real.exp (2 * α s r)) (Real.exp (2 * β s r))
          (α_t s r) (α_r s r) (β_t s r) (β_r s r) r θ lam mu nu)
        (dgam 0 lam mu nu) t) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt
        (fun ρ => gammaSphTD4 (Real.exp (2 * α t ρ)) (Real.exp (2 * β t ρ))
          (α_t t ρ) (α_r t ρ) (β_t t ρ) (β_r t ρ) ρ θ lam mu nu)
        (dgam 1 lam mu nu) r) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt
        (fun th => gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r th lam mu nu)
        (dgam 2 lam mu nu) θ) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt
        (fun _ => gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ lam mu nu)
        (dgam 3 lam mu nu) φ) := by
  intro e2a e2b dgam
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam mu nu
    have ht := gammaSphTD4_hasDerivAt_t (θ := θ) hαt hαtt hαtr_t hβt hβtt hβtr_t lam mu nu
    rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simpa [dgam, dgammaSphTD4, e2a, e2b] using ht
  · intro lam mu nu
    have hr_d := gammaSphTD4_hasDerivAt_r (θ := θ) hr hαr hαtr_r hαrr hβr hβtr_r hβrr lam mu nu
    rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simpa [dgam, dgammaSphTD4, e2a, e2b] using hr_d
  · intro lam mu nu
    exact gammaSphTD4_hasDerivAt_th_full e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
      (α_tt t r) (α_tr t r) (α_rr t r) (β_tt t r) (β_tr t r) (β_rr t r) r θ hs lam mu nu
  · intro lam mu nu
    have h0 : dgam 3 lam mu nu = 0 := by simp [dgam, dgammaSphTD4]
    rw [h0]
    exact hasDerivAt_const φ _

/-- `tauTimeGauge` satisfies `d tau / dt = exp(f(t))`, and `jacTimeGauge` realizes the exact
orientation-preserving diffeomorphism pullback from static Schwarzschild to time-gauged Schwarzschild. -/
theorem tauTimeGauge_pullback_and_converse_hasDerivAt
    (G M : ℝ) (f f' f'' : ℝ → ℝ) (t r θ φ : ℝ)
    (hr : 0 < r) (hneq : r ≠ 2 * G * M) (hsin : Real.sin θ ≠ 0)
    (hf_cont : Continuous f)
    (hf1 : HasDerivAt f (f' t) t) (hf2 : HasDerivAt f' (f'' t) t) :
    let ψ := 1 - 2 * G * M / r
    let e2a := Real.exp (2 * f t) * ψ
    let e2b := ψ⁻¹
    let ψ' := 2 * G * M / r ^ 2
    let ψ'' := -(4 * G * M / r ^ 3)
    let ar := ψ' / (2 * ψ)
    let arr := (ψ * ψ'' - ψ' ^ 2) / (2 * ψ ^ 2)
    let gam := gammaSphTD4 e2a e2b (f' t) ar 0 (-ar) r θ
    let dgam := dgammaSphTD4 e2a e2b (f' t) ar 0 (-ar) (f'' t) 0 arr 0 0 (-arr) r θ
    HasDerivAt (tauTimeGauge f) (Real.exp (f t)) t ∧
    (jacTimeGauge (f t)).det = Real.exp (f t) ∧
    0 < (jacTimeGauge (f t)).det ∧
    jacTimeGauge (f t) * jacTimeGaugeInv (f t) = 1 ∧
    (jacTimeGauge (f t))ᵀ * gSphTD4 ψ ψ⁻¹ r θ * jacTimeGauge (f t) =
      gSphTD4 e2a e2b r θ ∧
    (jacTimeGaugeInv (f t))ᵀ * gSphTD4 e2a e2b r θ * jacTimeGaugeInv (f t) =
      gSphTD4 ψ ψ⁻¹ r θ ∧
    (∀ mu nu : Fin 4,
      HasDerivAt
        (fun s => gSphTD4 (Real.exp (2 * f s) * ψ) e2b r θ mu nu)
        (dgSphTD4 e2a e2b (f' t) ar 0 (-ar) r θ 0 mu nu) t) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt
        (fun s => gammaSphTD4 (Real.exp (2 * f s) * ψ) e2b (f' s) ar 0 (-ar) r θ lam mu nu)
        (dgam 0 lam mu nu) t) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt
        (fun ρ => gammaSphTD4 (Real.exp (2 * f t) * (1 - 2 * G * M / ρ))
          (1 - 2 * G * M / ρ)⁻¹ (f' t) ((2 * G * M / ρ ^ 2) / (2 * (1 - 2 * G * M / ρ)))
          0 (-((2 * G * M / ρ ^ 2) / (2 * (1 - 2 * G * M / ρ)))) ρ θ lam mu nu)
        (dgam 1 lam mu nu) r) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt (fun th => gammaSphTD4 e2a e2b (f' t) ar 0 (-ar) r th lam mu nu)
        (dgam 2 lam mu nu) θ) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt (fun _ => gammaSphTD4 e2a e2b (f' t) ar 0 (-ar) r θ lam mu nu)
        (dgam 3 lam mu nu) φ) ∧
    (∀ mu nu : Fin 4,
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam mu nu = 0) := by
  intro ψ e2a e2b ψ' ψ'' ar arr gam dgam
  have hpsi : ψ ≠ 0 := by
    dsimp [ψ]; intro h0; apply hneq; field_simp [hr.ne'] at h0; linarith
  have htau : HasDerivAt (tauTimeGauge f) (Real.exp (f t)) t := by
    unfold tauTimeGauge
    exact ((Real.continuous_exp.comp hf_cont).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hdet : (jacTimeGauge (f t)).det = Real.exp (f t) := by
    rw [jacTimeGauge, Matrix.det_diagonal, Fin.prod_univ_four]
    simp
  have hdet_pos : 0 < (jacTimeGauge (f t)).det := by
    rw [hdet]; exact Real.exp_pos _
  have hjinv : jacTimeGauge (f t) * jacTimeGaugeInv (f t) = 1 := by
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp [jacTimeGauge, jacTimeGaugeInv, Matrix.mul_apply, Fin.sum_univ_four,
        ← Real.exp_add]
  have hpull : (jacTimeGauge (f t))ᵀ * gSphTD4 ψ ψ⁻¹ r θ * jacTimeGauge (f t) =
      gSphTD4 e2a e2b r θ := by
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp [jacTimeGauge, gSphTD4, Matrix.mul_apply, Fin.sum_univ_four, e2a, e2b,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hexp : Real.exp (2 * f t) = Real.exp (f t) * Real.exp (f t) := by
      rw [← Real.exp_add, show f t + f t = 2 * f t by ring]
    rw [hexp]; ring
  have hpull_inv : (jacTimeGaugeInv (f t))ᵀ * gSphTD4 e2a e2b r θ * jacTimeGaugeInv (f t) =
      gSphTD4 ψ ψ⁻¹ r θ := by
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp [jacTimeGaugeInv, gSphTD4, Matrix.mul_apply, Fin.sum_univ_four, e2a, e2b,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Real.exp_neg]
    have hexp : Real.exp (2 * f t) = Real.exp (f t) * Real.exp (f t) := by
      rw [← Real.exp_add, show f t + f t = 2 * f t by ring]
    rw [hexp]
    calc (Real.exp (f t))⁻¹ * (Real.exp (f t) * Real.exp (f t) * ψ) * (Real.exp (f t))⁻¹
        = ((Real.exp (f t))⁻¹ * Real.exp (f t)) * ((Real.exp (f t))⁻¹ * Real.exp (f t)) * ψ := by ring
      _ = ψ := by rw [inv_mul_cancel₀ (Real.exp_ne_zero (f t)), one_mul, one_mul]
  have he2a_t : HasDerivAt (fun s => Real.exp (2 * f s) * ψ) (2 * f' t * e2a) t := by
    have h := ((hf1.const_mul 2).exp).mul_const ψ
    refine h.congr_deriv ?_
    dsimp [e2a]; ring
  have hg_t : ∀ mu nu : Fin 4,
      HasDerivAt (fun s => gSphTD4 (Real.exp (2 * f s) * ψ) e2b r θ mu nu)
        (dgSphTD4 e2a e2b (f' t) ar 0 (-ar) r θ 0 mu nu) t := by
    intro mu nu
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp [gSphTD4, dgSphTD4, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;>
      first
      | exact hasDerivAt_const t _
      | exact he2a_t.fun_neg.congr_deriv (by ring)
  have hgam_t : ∀ lam mu nu : Fin 4,
      HasDerivAt
        (fun s => gammaSphTD4 (Real.exp (2 * f s) * ψ) e2b (f' s) ar 0 (-ar) r θ lam mu nu)
        (dgam 0 lam mu nu) t := by
    intro lam mu nu
    have ha_ne : e2a ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hpsi
    have hb_ne : e2b ≠ 0 := inv_ne_zero hpsi
    have h100 : HasDerivAt (fun s => ar * (Real.exp (2 * f s) * ψ) / e2b)
        ((e2a / e2b) * (2 * ar * f' t)) t := by
      have h := (he2a_t.const_mul ar).div_const e2b
      refine h.congr_deriv ?_
      field_simp [hb_ne]
    rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp only [gammaSphTD4, dgam, dgammaSphTD4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, zero_div] <;>
      first
      | exact hasDerivAt_const t _
      | exact hf2
      | (refine h100.congr_deriv ?_; ring)
      | (refine (hasDerivAt_const t _).congr_deriv ?_; ring)
  have hgam_r : ∀ lam mu nu : Fin 4,
      HasDerivAt
        (fun ρ => gammaSphTD4 (Real.exp (2 * f t) * (1 - 2 * G * M / ρ))
          (1 - 2 * G * M / ρ)⁻¹ (f' t) ((2 * G * M / ρ ^ 2) / (2 * (1 - 2 * G * M / ρ)))
          0 (-((2 * G * M / ρ ^ 2) / (2 * (1 - 2 * G * M / ρ)))) ρ θ lam mu nu)
        (dgam 1 lam mu nu) r := by
    intro lam mu nu
    have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
    have hpsi_d : HasDerivAt (fun ρ => 1 - 2 * G * M / ρ) ψ' r := by
      have hdiv := (hasDerivAt_const r (2 * G * M)).fun_div hid hr.ne'
      refine (hdiv.const_sub 1).congr_deriv ?_
      dsimp [ψ']; field_simp [hr.ne']; ring
    have hpsi'_d : HasDerivAt (fun ρ => 2 * G * M / ρ ^ 2) ψ'' r := by
      have hr2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * r) r :=
        (hid.fun_pow 2).congr_deriv (by simp [Nat.cast_ofNat])
      have hdiv := (hasDerivAt_const r (2 * G * M)).fun_div hr2 (pow_ne_zero 2 hr.ne')
      refine hdiv.congr_deriv ?_
      dsimp [ψ'']; field_simp [hr.ne']; ring
    have har_d : HasDerivAt
        (fun ρ => (2 * G * M / ρ ^ 2) / (2 * (1 - 2 * G * M / ρ))) arr r := by
      have hq := hpsi'_d.fun_div (hpsi_d.const_mul 2) (mul_ne_zero two_ne_zero hpsi)
      refine hq.congr_deriv ?_
      dsimp [arr, ψ, ψ', ψ'']; field_simp [hpsi]
    have he2a_r : HasDerivAt (fun ρ => Real.exp (2 * f t) * (1 - 2 * G * M / ρ))
        (Real.exp (2 * f t) * ψ') r := hpsi_d.const_mul (Real.exp (2 * f t))
    have he2b_r : HasDerivAt (fun ρ => (1 - 2 * G * M / ρ)⁻¹) (-(ψ' / ψ ^ 2)) r := by
      have h := hpsi_d.inv hpsi
      refine h.congr_deriv ?_
      dsimp [ψ, ψ']; ring
    have h100 : HasDerivAt
        (fun ρ => ((2 * G * M / ρ ^ 2) / (2 * (1 - 2 * G * M / ρ))) *
          (Real.exp (2 * f t) * (1 - 2 * G * M / ρ)) / (1 - 2 * G * M / ρ)⁻¹)
        ((e2a / e2b) * (arr + 2 * ar * (ar - (-ar)))) r := by
      have hnum := har_d.fun_mul he2a_r
      have hq := hnum.fun_div he2b_r (inv_ne_zero hpsi)
      refine hq.congr_deriv ?_
      dsimp [e2a, e2b, ar, arr, ψ, ψ', ψ'']
      field_simp [hpsi]; ring
    have h122 : HasDerivAt (fun ρ => -ρ / (1 - 2 * G * M / ρ)⁻¹)
        ((2 * (-ar) * r - 1) / e2b) r := by
      have hq := hid.fun_neg.fun_div he2b_r (inv_ne_zero hpsi)
      refine hq.congr_deriv ?_
      dsimp [e2b, ar, ψ, ψ']; field_simp [hpsi]; ring
    have h133 : HasDerivAt (fun ρ => -ρ * Real.sin θ ^ 2 / (1 - 2 * G * M / ρ)⁻¹)
        ((2 * (-ar) * r - 1) * Real.sin θ ^ 2 / e2b) r := by
      have hq := (hid.fun_neg.mul_const (Real.sin θ ^ 2)).fun_div he2b_r (inv_ne_zero hpsi)
      refine hq.congr_deriv ?_
      dsimp [e2b, ar, ψ, ψ']; field_simp [hpsi]; ring
    have hinvr : HasDerivAt (fun ρ : ℝ => 1 / ρ) (-(1 / r ^ 2)) r := by
      have hq := (hasDerivAt_const r (1 : ℝ)).fun_div hid hr.ne'
      refine hq.congr_deriv ?_; ring
    rcases fin4_cases lam with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp only [gammaSphTD4, dgam, dgammaSphTD4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, zero_div] <;>
      first
      | exact hasDerivAt_const r _
      | exact har_d
      | exact har_d.fun_neg
      | (refine h100.congr_deriv ?_; ring)
      | exact h122
      | exact h133
      | exact hinvr
      | (refine (hasDerivAt_const r _).congr_deriv ?_; ring)
  have hgam_th : ∀ lam mu nu : Fin 4,
      HasDerivAt (fun th => gammaSphTD4 e2a e2b (f' t) ar 0 (-ar) r th lam mu nu)
        (dgam 2 lam mu nu) θ := fun lam mu nu =>
    gammaSphTD4_hasDerivAt_th_full e2a e2b (f' t) ar 0 (-ar) (f'' t) 0 arr 0 0 (-arr) r θ hsin lam mu nu
  have hgam_ph : ∀ lam mu nu : Fin 4,
      HasDerivAt (fun _ => gammaSphTD4 e2a e2b (f' t) ar 0 (-ar) r θ lam mu nu)
        (dgam 3 lam mu nu) φ := fun lam mu nu => by
    have h0 : dgam 3 lam mu nu = 0 := by simp [dgam, dgammaSphTD4]
    rw [h0]; exact hasDerivAt_const φ _
  have heinst : ∀ mu nu : Fin 4,
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam mu nu = 0 :=
    ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring.2.1.2 G M f f' f'' t r θ hr hneq hsin
  exact ⟨htau, hdet, hdet_pos, hjinv, hpull, hpull_inv, hg_t, hgam_t, hgam_r, hgam_th, hgam_ph, heinst⟩

/-- General non-diagonal spherical metric reduction: `jacDiagSph A B` (`det = 1`) eliminates `g_{tr} = B`,
and Lorentzian signature `A < 0, A * C - B^2 < 0` forces `C - B^2 / A > 0`, giving diagonal `gSphTD4`. -/
theorem generalSpherical_diagonalization_and_signature (A B C r θ : ℝ)
    (hA : A ≠ 0) :
    (jacDiagSph A B).det = 1 ∧
    (jacDiagSph A B)ᵀ * gSphGen4 A B C r θ * jacDiagSph A B =
      Matrix.diagonal ![A, C - B ^ 2 / A, r ^ 2, r ^ 2 * Real.sin θ ^ 2] ∧
    (A < 0 → A * C - B ^ 2 < 0 →
      0 < -A ∧ 0 < C - B ^ 2 / A ∧
      let α0 := (1 / 2 : ℝ) * Real.log (-A)
      let β0 := (1 / 2 : ℝ) * Real.log (C - B ^ 2 / A)
      (jacDiagSph A B)ᵀ * gSphGen4 A B C r θ * jacDiagSph A B =
        gSphTD4 (Real.exp (2 * α0)) (Real.exp (2 * β0)) r θ) := by
  have hdet : (jacDiagSph A B).det = 1 := by
    rw [det_fin4_kerr]
    simp [jacDiagSph, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hdiag : (jacDiagSph A B)ᵀ * gSphGen4 A B C r θ * jacDiagSph A B =
      Matrix.diagonal ![A, C - B ^ 2 / A, r ^ 2, r ^ 2 * Real.sin θ ^ 2] := by
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp [jacDiagSph, gSphGen4, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      (field_simp [hA]; ring)
  refine ⟨hdet, hdiag, fun hAneg hlor => ?_⟩
  have hApos : 0 < -A := neg_pos.mpr hAneg
  have hCpos : 0 < C - B ^ 2 / A := by
    have hnum : 0 < -(A * C - B ^ 2) := neg_pos.mpr hlor
    have heq : C - B ^ 2 / A = -(A * C - B ^ 2) / (-A) := by
      field_simp [hA]
    rw [heq]
    exact div_pos hnum hApos
  refine ⟨hApos, hCpos, ?_⟩
  intro α0 β0
  rw [hdiag]
  have ha : Real.exp (2 * α0) = -A := by
    dsimp [α0]
    rw [show 2 * ((1 / 2 : ℝ) * Real.log (-A)) = Real.log (-A) by ring, Real.exp_log hApos]
  have hb : Real.exp (2 * β0) = C - B ^ 2 / A := by
    dsimp [β0]
    rw [show 2 * ((1 / 2 : ℝ) * Real.log (C - B ^ 2 / A)) = Real.log (C - B ^ 2 / A) by ring,
      Real.exp_log hCpos]
  rw [ha, hb]
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [gSphTD4, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Explicit positive-mass (`G > 0, M > 0, r_0 = 2 G M > 0`) exterior Schwarzschild witness
satisfying every hypothesis of `birkhoff_uniqueness` on `(2 G M, +infty)` with `C = 2 G M > 0`. -/
theorem birkhoff_positiveMass_exterior_witness
    (G M : ℝ) (f f' f'' : ℝ → ℝ) (θ : ℝ)
    (hG : 0 < G) (hM : 0 < M) (hsin : Real.sin θ ≠ 0)
    (hf1 : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t) :
    let r0 := 2 * G * M
    let ψ : ℝ → ℝ := fun r => 1 - 2 * G * M / r
    let ψ' : ℝ → ℝ := fun r => 2 * G * M / r ^ 2
    let ψ'' : ℝ → ℝ := fun r => -(4 * G * M / r ^ 3)
    let α : ℝ → ℝ → ℝ := fun t r => f t + (1 / 2 : ℝ) * Real.log (ψ r)
    let β : ℝ → ℝ → ℝ := fun _ r => -(1 / 2 : ℝ) * Real.log (ψ r)
    let α_t : ℝ → ℝ → ℝ := fun t _ => f' t
    let α_r : ℝ → ℝ → ℝ := fun _ r => ψ' r / (2 * ψ r)
    let β_t : ℝ → ℝ → ℝ := fun _ _ => 0
    let β_r : ℝ → ℝ → ℝ := fun _ r => -(ψ' r / (2 * ψ r))
    let α_tt : ℝ → ℝ → ℝ := fun t _ => f'' t
    let α_rr : ℝ → ℝ → ℝ := fun _ r => (ψ r * ψ'' r - ψ' r ^ 2) / (2 * ψ r ^ 2)
    let β_rr : ℝ → ℝ → ℝ := fun _ r => -((ψ r * ψ'' r - ψ' r ^ 2) / (2 * ψ r ^ 2))
    0 < r0 ∧
    (∀ t r : ℝ, r0 < r →
      HasDerivAt (fun s => α s r) (α_t t r) t ∧
      HasDerivAt (fun s => α_t s r) (α_tt t r) t ∧
      HasDerivAt (fun s => β s r) (β_t t r) t ∧
      HasDerivAt (fun ρ => α t ρ) (α_r t r) r ∧
      HasDerivAt (fun ρ => β t ρ) (β_r t r) r) ∧
    (∀ t r : ℝ, r0 < r →
      let e2a := Real.exp (2 * α t r)
      let e2b := Real.exp (2 * β t r)
      let gam := gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ
      let dgam := dgammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
        (α_tt t r) 0 (α_rr t r) 0 0 (β_rr t r) r θ
      let g := gSphTD4 e2a e2b r θ
      let gInv := gSphTD4Inv e2a e2b r θ
      einstein4 g gInv gam dgam 0 1 = 0 ∧
      gInv 0 0 * einstein4 g gInv gam dgam 0 0 = 0 ∧
      gInv 1 1 * einstein4 g gInv gam dgam 1 1 = 0) ∧
    (∀ t r : ℝ, r0 < r → Real.exp (-2 * β t r) = 1 - (2 * G * M) / r) := by
  intro r0 ψ ψ' ψ'' α β α_t α_r β_t β_r α_tt α_rr β_rr
  have hr0 : 0 < r0 := by dsimp [r0]; positivity
  have hpsi_pos : ∀ r : ℝ, r0 < r → 0 < ψ r := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hr0 hr
    dsimp [ψ, r0] at hr ⊢
    rw [sub_pos, div_lt_one hr_pos]
    exact hr
  have hder : ∀ t r : ℝ, r0 < r →
      HasDerivAt (fun s => α s r) (α_t t r) t ∧
      HasDerivAt (fun s => α_t s r) (α_tt t r) t ∧
      HasDerivAt (fun s => β s r) (β_t t r) t ∧
      HasDerivAt (fun ρ => α t ρ) (α_r t r) r ∧
      HasDerivAt (fun ρ => β t ρ) (β_r t r) r := by
    intro t r hr
    have hr_pos : 0 < r := lt_trans hr0 hr
    have hp : ψ r ≠ 0 := (hpsi_pos r hr).ne'
    have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
    have hpsi_d : HasDerivAt ψ (ψ' r) r := by
      have hdiv := (hasDerivAt_const r (2 * G * M)).fun_div hid hr_pos.ne'
      refine (hdiv.const_sub 1).congr_deriv ?_
      dsimp [ψ']; field_simp [hr_pos.ne']; ring
    have hlog_d : HasDerivAt (fun ρ => Real.log (ψ ρ)) (ψ' r / ψ r) r := hpsi_d.log hp
    have hαt : HasDerivAt (fun s => α s r) (α_t t r) t := by
      dsimp [α, α_t]; exact (hf1 t).add_const ((1 / 2 : ℝ) * Real.log (ψ r))
    have hαtt : HasDerivAt (fun s => α_t s r) (α_tt t r) t := by
      dsimp [α_t, α_tt]; exact hf2 t
    have hαr : HasDerivAt (fun ρ => α t ρ) (α_r t r) r := by
      have h := (hlog_d.const_mul (1 / 2 : ℝ)).const_add (f t)
      refine h.congr_deriv ?_
      dsimp [α_r]; ring_nf
    have hβr : HasDerivAt (fun ρ => β t ρ) (β_r t r) r := by
      have h := hlog_d.const_mul (-(1 / 2 : ℝ))
      refine h.congr_deriv ?_
      dsimp [β_r]; ring_nf
    exact ⟨hαt, hαtt, hasDerivAt_const t _, hαr, hβr⟩
  have hvac : ∀ t r : ℝ, r0 < r →
      let e2a := Real.exp (2 * α t r)
      let e2b := Real.exp (2 * β t r)
      let gam := gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ
      let dgam := dgammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
        (α_tt t r) 0 (α_rr t r) 0 0 (β_rr t r) r θ
      let g := gSphTD4 e2a e2b r θ
      let gInv := gSphTD4Inv e2a e2b r θ
      einstein4 g gInv gam dgam 0 1 = 0 ∧
      gInv 0 0 * einstein4 g gInv gam dgam 0 0 = 0 ∧
      gInv 1 1 * einstein4 g gInv gam dgam 1 1 = 0 := by
    intro t r hr
    have hr_pos : 0 < r := lt_trans hr0 hr
    have hp_pos : 0 < ψ r := hpsi_pos r hr
    have hneq : r ≠ 2 * G * M := hr.ne'
    have he2a : Real.exp (2 * α t r) = Real.exp (2 * f t) * ψ r := by
      dsimp [α]
      rw [show 2 * (f t + (1 / 2 : ℝ) * Real.log (ψ r)) = 2 * f t + Real.log (ψ r) by ring,
        Real.exp_add, Real.exp_log hp_pos]
    have he2b : Real.exp (2 * β t r) = (ψ r)⁻¹ := by
      dsimp [β]
      rw [show 2 * (-(1 / 2 : ℝ) * Real.log (ψ r)) = -Real.log (ψ r) by ring,
        Real.exp_neg, Real.exp_log hp_pos]
    have hconv := ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring.2.1.2
      G M f f' f'' t r θ hr_pos hneq hsin
    dsimp only at hconv
    have hall : ∀ mu nu : Fin 4,
        einstein4 (gSphTD4 (Real.exp (2 * α t r)) (Real.exp (2 * β t r)) r θ)
          (gSphTD4Inv (Real.exp (2 * α t r)) (Real.exp (2 * β t r)) r θ)
          (gammaSphTD4 (Real.exp (2 * α t r)) (Real.exp (2 * β t r)) (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ)
          (dgammaSphTD4 (Real.exp (2 * α t r)) (Real.exp (2 * β t r)) (α_t t r) (α_r t r) (β_t t r) (β_r t r)
            (α_tt t r) 0 (α_rr t r) 0 0 (β_rr t r) r θ) mu nu = 0 := by
      intro mu nu
      simpa [he2a, he2b, α_t, α_r, β_t, β_r, α_tt, α_rr, β_rr, ψ, ψ', ψ''] using hconv mu nu
    refine ⟨hall 0 1, ?_, ?_⟩
    · rw [hall 0 0, mul_zero]
    · rw [hall 1 1, mul_zero]
  have hC : ∀ t r : ℝ, r0 < r → Real.exp (-2 * β t r) = 1 - (2 * G * M) / r := by
    intro t r hr
    have hp_pos : 0 < ψ r := hpsi_pos r hr
    dsimp [β]
    rw [show -2 * (-(1 / 2 : ℝ) * Real.log (ψ r)) = Real.log (ψ r) by ring,
      Real.exp_log hp_pos]
  exact ⟨hr0, hder, hvac, hC⟩

/-- **Headline Theorem 1 (`Birkhoff_GeneralSphericalReduction_HasDerivAt_And_TimeGaugePullback`, `CRY-148`):**
Closes ALL Audit CS1 gaps on Birkhoff's theorem (`CRY-148`):
1. Public `HasDerivAt` links for `gSphTD4 -> dgSphTD4` (`64` derivatives) and `gammaSphTD4 -> dgammaSphTD4`
   (`256` derivatives) wrt all `4` coordinates `(t, r, theta, phi)`.
2. Explicit `tauTimeGauge` diffeomorphism pullback via `jacTimeGauge` (`det = exp(f t) > 0`), wiring
   `HasDerivAt f f' t`, `HasDerivAt f' f'' t` into `16`-component `einstein4 = 0`.
3. General non-diagonal spherical metric `gSphGen4` (`g_{tr} = B != 0`) diagonalization via unit-determinant
   `jacDiagSph` and Lorentzian signature implication (`A < 0, A C - B^2 < 0 -> 0 < -A, 0 < C - B^2 / A`).
4. Non-vacuous exterior Birkhoff uniqueness (`r > r_0 >= 0`) + explicit positive-mass witness (`M > 0, C = 2 G M > 0`). -/
theorem Birkhoff_GeneralSphericalReduction_HasDerivAt_And_TimeGaugePullback :
    (∀ (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr : ℝ → ℝ → ℝ)
      (t r θ φ : ℝ), r ≠ 0 → Real.sin θ ≠ 0 →
      HasDerivAt (fun s => α s r) (α_t t r) t →
      HasDerivAt (fun s => α_t s r) (α_tt t r) t →
      HasDerivAt (fun s => α_r s r) (α_tr t r) t →
      HasDerivAt (fun s => β s r) (β_t t r) t →
      HasDerivAt (fun s => β_t s r) (β_tt t r) t →
      HasDerivAt (fun s => β_r s r) (β_tr t r) t →
      HasDerivAt (fun ρ => α t ρ) (α_r t r) r →
      HasDerivAt (fun ρ => α_t t ρ) (α_tr t r) r →
      HasDerivAt (fun ρ => α_r t ρ) (α_rr t r) r →
      HasDerivAt (fun ρ => β t ρ) (β_r t r) r →
      HasDerivAt (fun ρ => β_t t ρ) (β_tr t r) r →
      HasDerivAt (fun ρ => β_r t ρ) (β_rr t r) r →
      let e2a := Real.exp (2 * α t r)
      let e2b := Real.exp (2 * β t r)
      let dg := dgSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ
      let dgam := dgammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
        (α_tt t r) (α_tr t r) (α_rr t r) (β_tt t r) (β_tr t r) (β_rr t r) r θ
      (∀ mu nu : Fin 4,
        HasDerivAt (fun s => gSphTD4 (Real.exp (2 * α s r)) (Real.exp (2 * β s r)) r θ mu nu)
          (dg 0 mu nu) t ∧
        HasDerivAt (fun ρ => gSphTD4 (Real.exp (2 * α t ρ)) (Real.exp (2 * β t ρ)) ρ θ mu nu)
          (dg 1 mu nu) r ∧
        HasDerivAt (fun th => gSphTD4 e2a e2b r th mu nu) (dg 2 mu nu) θ ∧
        HasDerivAt (fun _ => gSphTD4 e2a e2b r θ mu nu) (dg 3 mu nu) φ) ∧
      (∀ lam mu nu : Fin 4,
        HasDerivAt
          (fun s => gammaSphTD4 (Real.exp (2 * α s r)) (Real.exp (2 * β s r))
            (α_t s r) (α_r s r) (β_t s r) (β_r s r) r θ lam mu nu) (dgam 0 lam mu nu) t ∧
        HasDerivAt
          (fun ρ => gammaSphTD4 (Real.exp (2 * α t ρ)) (Real.exp (2 * β t ρ))
            (α_t t ρ) (α_r t ρ) (β_t t ρ) (β_r t ρ) ρ θ lam mu nu) (dgam 1 lam mu nu) r ∧
        HasDerivAt
          (fun th => gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r th lam mu nu)
          (dgam 2 lam mu nu) θ ∧
        HasDerivAt
          (fun _ => gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ lam mu nu)
          (dgam 3 lam mu nu) φ)) ∧
    (∀ (G M : ℝ) (f f' f'' : ℝ → ℝ) (t r θ : ℝ),
      0 < r → r ≠ 2 * G * M → Real.sin θ ≠ 0 → Continuous f →
      HasDerivAt f (f' t) t → HasDerivAt f' (f'' t) t →
      let ψ := 1 - 2 * G * M / r
      let e2a := Real.exp (2 * f t) * ψ
      let e2b := ψ⁻¹
      let ψ' := 2 * G * M / r ^ 2
      let ψ'' := -(4 * G * M / r ^ 3)
      let ar := ψ' / (2 * ψ)
      let arr := (ψ * ψ'' - ψ' ^ 2) / (2 * ψ ^ 2)
      let gam := gammaSphTD4 e2a e2b (f' t) ar 0 (-ar) r θ
      let dgam := dgammaSphTD4 e2a e2b (f' t) ar 0 (-ar) (f'' t) 0 arr 0 0 (-arr) r θ
      HasDerivAt (tauTimeGauge f) (Real.exp (f t)) t ∧
      0 < (jacTimeGauge (f t)).det ∧
      (jacTimeGauge (f t))ᵀ * gSphTD4 ψ ψ⁻¹ r θ * jacTimeGauge (f t) = gSphTD4 e2a e2b r θ ∧
      (∀ mu nu : Fin 4,
        HasDerivAt
          (fun s => gSphTD4 (Real.exp (2 * f s) * ψ) e2b r θ mu nu)
          (dgSphTD4 e2a e2b (f' t) ar 0 (-ar) r θ 0 mu nu) t) ∧
      (∀ lam mu nu : Fin 4,
        HasDerivAt
          (fun s => gammaSphTD4 (Real.exp (2 * f s) * ψ) e2b (f' s) ar 0 (-ar) r θ lam mu nu)
          (dgam 0 lam mu nu) t) ∧
      (∀ mu nu : Fin 4, einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam mu nu = 0)) ∧
    (∀ A B C r θ : ℝ, A ≠ 0 →
      (jacDiagSph A B).det = 1 ∧
      (jacDiagSph A B)ᵀ * gSphGen4 A B C r θ * jacDiagSph A B =
        Matrix.diagonal ![A, C - B ^ 2 / A, r ^ 2, r ^ 2 * Real.sin θ ^ 2] ∧
      (A < 0 → A * C - B ^ 2 < 0 →
        0 < -A ∧ 0 < C - B ^ 2 / A ∧
        (jacDiagSph A B)ᵀ * gSphGen4 A B C r θ * jacDiagSph A B =
          gSphTD4 (Real.exp (2 * ((1 / 2 : ℝ) * Real.log (-A))))
            (Real.exp (2 * ((1 / 2 : ℝ) * Real.log (C - B ^ 2 / A)))) r θ)) ∧
    ((∀ (r0 : ℝ) (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr : ℝ → ℝ → ℝ) (θ : ℝ),
        0 ≤ r0 → Real.sin θ ≠ 0 →
        (∀ t r : ℝ, r0 < r →
          HasDerivAt (fun s => β s r) (β_t t r) t ∧
          HasDerivAt (fun ρ => α t ρ) (α_r t r) r ∧
          HasDerivAt (fun ρ => β t ρ) (β_r t r) r) →
        (∀ t r : ℝ, r0 < r →
          let e2a := Real.exp (2 * α t r)
          let e2b := Real.exp (2 * β t r)
          let gam := gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ
          let dgam := dgammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
            (α_tt t r) (α_tr t r) (α_rr t r) (β_tt t r) (β_tr t r) (β_rr t r) r θ
          let g := gSphTD4 e2a e2b r θ
          let gInv := gSphTD4Inv e2a e2b r θ
          einstein4 g gInv gam dgam 0 1 = 0 ∧
          gInv 0 0 * einstein4 g gInv gam dgam 0 0 = 0 ∧
          gInv 1 1 * einstein4 g gInv gam dgam 1 1 = 0) →
        (∀ t r : ℝ, r0 < r → β t r = β 0 r) ∧
        (∃ C : ℝ, ∀ t r : ℝ, r0 < r → Real.exp (-2 * β t r) = 1 - C / r) ∧
        (∃ f : ℝ → ℝ, ∀ t r : ℝ, r0 < r →
          α t r = -β 0 r + f t ∧
          Real.exp (2 * α t r) = Real.exp (2 * f t) * Real.exp (-2 * β 0 r))) ∧
      (∀ (G M : ℝ) (f f' f'' : ℝ → ℝ) (θ : ℝ),
        0 < G → 0 < M → Real.sin θ ≠ 0 →
        (∀ t : ℝ, HasDerivAt f (f' t) t) →
        (∀ t : ℝ, HasDerivAt f' (f'' t) t) →
        let r0 := 2 * G * M
        let ψ : ℝ → ℝ := fun r => 1 - 2 * G * M / r
        let ψ' : ℝ → ℝ := fun r => 2 * G * M / r ^ 2
        let ψ'' : ℝ → ℝ := fun r => -(4 * G * M / r ^ 3)
        let α : ℝ → ℝ → ℝ := fun t r => f t + (1 / 2 : ℝ) * Real.log (ψ r)
        let β : ℝ → ℝ → ℝ := fun _ r => -(1 / 2 : ℝ) * Real.log (ψ r)
        0 < r0 ∧
        (∀ t r : ℝ, r0 < r →
          HasDerivAt (fun s => α s r) (f' t) t ∧
          HasDerivAt f' (f'' t) t ∧
          HasDerivAt (fun s => β s r) 0 t ∧
          HasDerivAt (fun ρ => α t ρ) (ψ' r / (2 * ψ r)) r ∧
          HasDerivAt (fun ρ => β t ρ) (-(ψ' r / (2 * ψ r))) r) ∧
        (∀ t r : ℝ, r0 < r → Real.exp (-2 * β t r) = 1 - (2 * G * M) / r) ∧
        (∀ t r : ℝ, r0 < r →
          let e2a := Real.exp (2 * α t r)
          let e2b := Real.exp (2 * β t r)
          let gam := gammaSphTD4 e2a e2b (f' t) (ψ' r / (2 * ψ r)) 0 (-(ψ' r / (2 * ψ r))) r θ
          let dgam := dgammaSphTD4 e2a e2b (f' t) (ψ' r / (2 * ψ r)) 0 (-(ψ' r / (2 * ψ r)))
            (f'' t) 0 ((ψ r * ψ'' r - ψ' r ^ 2) / (2 * ψ r ^ 2)) 0 0
            (-((ψ r * ψ'' r - ψ' r ^ 2) / (2 * ψ r ^ 2))) r θ
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 0 1 = 0 ∧
          gSphTD4Inv e2a e2b r θ 0 0 *
            einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 0 0 = 0 ∧
          gSphTD4Inv e2a e2b r θ 1 1 *
            einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 1 1 = 0))) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr t r θ φ hr hs
      hαt hαtt hαtr_t hβt hβtt hβtr_t hαr hαtr_r hαrr hβr hβtr_r hβrr
    obtain ⟨hg0, hg1, hg2, hg3⟩ := gSphTD4_hasDerivAt_all α β α_t α_r β_t β_r t r θ φ hαt hβt hαr hβr
    obtain ⟨hc0, hc1, hc2, hc3⟩ := gammaSphTD4_hasDerivAt_all
      α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr t r θ φ hr hs
      hαt hαtt hαtr_t hβt hβtt hβtr_t hαr hαtr_r hαrr hβr hβtr_r hβrr
    exact ⟨fun mu nu => ⟨hg0 mu nu, hg1 mu nu, hg2 mu nu, hg3 mu nu⟩,
      fun lam mu nu => ⟨hc0 lam mu nu, hc1 lam mu nu, hc2 lam mu nu, hc3 lam mu nu⟩⟩
  · intro G M f f' f'' t r θ hr hneq hsin hf_cont hf1 hf2
    obtain ⟨htau, _, hdet_pos, _, hpull, _, hg_t, hgam_t, _, _, _, heinst⟩ :=
      tauTimeGauge_pullback_and_converse_hasDerivAt G M f f' f'' t r θ 0 hr hneq hsin hf_cont hf1 hf2
    exact ⟨htau, hdet_pos, hpull, hg_t, hgam_t, heinst⟩
  · intro A B C r θ hA
    exact generalSpherical_diagonalization_and_signature A B C r θ hA
  · intro r0 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr θ hr0 hsin hder hvac
    obtain ⟨hstat, hC, f, hf⟩ :=
      ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring.2.1.1
        r0 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr θ hr0 hsin hder hvac
    refine ⟨hstat, hC, f, fun t r hr => ⟨hf t r hr, ?_⟩⟩
    rw [hf t r hr, show 2 * (-β 0 r + f t) = 2 * f t + -2 * β 0 r by ring, Real.exp_add]
  · intro G M f f' f'' θ hG hM hsin hf1 hf2
    obtain ⟨hr0, hder, hvac, hC⟩ := birkhoff_positiveMass_exterior_witness G M f f' f'' θ hG hM hsin hf1 hf2
    exact ⟨hr0, hder, hC, hvac⟩

/-! ## §2. Complete `4 x 4` Vacuum Kerr Einstein Proof & Metric-Derived Horizon Laws (`CRY-146`) -/

/-- Kerr metric conformal factor `Sigma(a, r, y) = r^2 + a^2 y^2` (`y = cos theta`). -/
def sigmaKerrY (a r y : ℝ) : ℝ :=
  r ^ 2 + a ^ 2 * y ^ 2

/-- Kerr algebraic polar factor `s2(y) = 1 - y^2 = sin^2 theta`. -/
def s2Kerr (y : ℝ) : ℝ :=
  1 - y ^ 2

/-- Full `4 x 4` Boyer-Lindquist Kerr metric `gKerrY` in algebraic coordinates `(t, r, y = cos theta, phi)`. -/
noncomputable def gKerrY (G M a r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun
  | 0, 0 => -(1 - 2 * G * M * r / sigmaKerrY a r y)
  | 0, 3 | 3, 0 => -2 * G * M * a * r * s2Kerr y / sigmaKerrY a r y
  | 1, 1 => sigmaKerrY a r y / deltaKerr G M a r
  | 2, 2 => sigmaKerrY a r y / s2Kerr y
  | 3, 3 => ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * deltaKerr G M a r * s2Kerr y) * s2Kerr y / sigmaKerrY a r y
  | _, _ => 0

/-- Exact analytic `4 x 4` inverse Boyer-Lindquist Kerr metric `gKerrYInv`. -/
noncomputable def gKerrYInv (G M a r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun
  | 0, 0 => -((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * deltaKerr G M a r * s2Kerr y) /
      (sigmaKerrY a r y * deltaKerr G M a r)
  | 0, 3 | 3, 0 => -2 * G * M * a * r / (sigmaKerrY a r y * deltaKerr G M a r)
  | 1, 1 => deltaKerr G M a r / sigmaKerrY a r y
  | 2, 2 => s2Kerr y / sigmaKerrY a r y
  | 3, 3 => (deltaKerr G M a r - a ^ 2 * s2Kerr y) / (sigmaKerrY a r y * deltaKerr G M a r * s2Kerr y)
  | _, _ => 0

/-- Radial partial derivative `d_r (gKerrY)_{alpha beta}`. -/
noncomputable def dgKerrY_r (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 2 * G * M * (a ^ 2 * y ^ 2 - r ^ 2) / sigmaKerrY a r y ^ 2
  | 0, 3 | 3, 0 => -a * s2Kerr y * (2 * G * M * (a ^ 2 * y ^ 2 - r ^ 2) / sigmaKerrY a r y ^ 2)
  | 1, 1 => (2 * r * deltaKerr G M a r - sigmaKerrY a r y * (2 * r - 2 * G * M)) / deltaKerr G M a r ^ 2
  | 2, 2 => 2 * r / s2Kerr y
  | 3, 3 => (2 * r + a ^ 2 * s2Kerr y * (2 * G * M * (a ^ 2 * y ^ 2 - r ^ 2) / sigmaKerrY a r y ^ 2)) *
      s2Kerr y
  | _, _ => 0

/-- Polar partial derivative `d_y (gKerrY)_{alpha beta}`. -/
noncomputable def dgKerrY_y (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -4 * G * M * a ^ 2 * r * y / sigmaKerrY a r y ^ 2
  | 0, 3 | 3, 0 => 2 * G * M * a * r * (2 * y * (sigmaKerrY a r y + a ^ 2 * s2Kerr y)) /
      sigmaKerrY a r y ^ 2
  | 1, 1 => 2 * a ^ 2 * y / deltaKerr G M a r
  | 2, 2 => 2 * y * (r ^ 2 + a ^ 2) / s2Kerr y ^ 2
  | 3, 3 => -2 * y * (r ^ 2 + a ^ 2) +
      a ^ 2 * s2Kerr y ^ 2 * (-4 * G * M * a ^ 2 * r * y / sigmaKerrY a r y ^ 2) -
      4 * y * a ^ 2 * s2Kerr y * (2 * G * M * r / sigmaKerrY a r y)
  | _, _ => 0

/-- Exact coordinate partial derivatives `d_mu (gKerrY)_{alpha beta}` (`0` for `mu = 0, 3`). -/
noncomputable def dgKerrY (G M a r y : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 0
  | 1 => Matrix.of (dgKerrY_r G M a r y)
  | 2 => Matrix.of (dgKerrY_y G M a r y)
  | 3 => 0

/-- Kerr Christoffel entries `Gamma^0_{mu nu}`. -/
noncomputable def gammaKerrY_0 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 => G * M * (r ^ 2 + a ^ 2) * (r ^ 2 - a ^ 2 * y ^ 2) /
      (sigmaKerrY a r y ^ 2 * deltaKerr G M a r)
  | 0, 2 | 2, 0 => 2 * G * M * a ^ 2 * r * y / sigmaKerrY a r y ^ 2
  | 1, 3 | 3, 1 => -G * M * a * s2Kerr y *
      (r ^ 2 * (3 * r ^ 2 + a ^ 2) + a ^ 2 * y ^ 2 * (r ^ 2 - a ^ 2)) /
      (sigmaKerrY a r y ^ 2 * deltaKerr G M a r)
  | 2, 3 | 3, 2 => -2 * G * M * a ^ 3 * r * y * s2Kerr y / sigmaKerrY a r y ^ 2
  | _, _ => 0

/-- Kerr Christoffel entries `Gamma^1_{mu nu}`. -/
noncomputable def gammaKerrY_1 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => G * M * deltaKerr G M a r * (r ^ 2 - a ^ 2 * y ^ 2) / sigmaKerrY a r y ^ 3
  | 0, 3 | 3, 0 => -G * M * a * deltaKerr G M a r * s2Kerr y * (r ^ 2 - a ^ 2 * y ^ 2) /
      sigmaKerrY a r y ^ 3
  | 1, 1 => (r * a ^ 2 * s2Kerr y - G * M * (r ^ 2 - a ^ 2 * y ^ 2)) /
      (sigmaKerrY a r y * deltaKerr G M a r)
  | 1, 2 | 2, 1 => a ^ 2 * y / sigmaKerrY a r y
  | 2, 2 => -r * deltaKerr G M a r / (sigmaKerrY a r y * s2Kerr y)
  | 3, 3 => -deltaKerr G M a r * s2Kerr y *
      (r * sigmaKerrY a r y ^ 2 - G * M * a ^ 2 * s2Kerr y * (r ^ 2 - a ^ 2 * y ^ 2)) /
      sigmaKerrY a r y ^ 3
  | _, _ => 0

/-- Kerr Christoffel entries `Gamma^2_{mu nu}`. -/
noncomputable def gammaKerrY_2 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 2 * G * M * a ^ 2 * r * y * s2Kerr y / sigmaKerrY a r y ^ 3
  | 0, 3 | 3, 0 => -2 * G * M * a * r * y * (r ^ 2 + a ^ 2) * s2Kerr y / sigmaKerrY a r y ^ 3
  | 1, 1 => -a ^ 2 * y * s2Kerr y / (sigmaKerrY a r y * deltaKerr G M a r)
  | 1, 2 | 2, 1 => r / sigmaKerrY a r y
  | 2, 2 => y * (r ^ 2 + a ^ 2) / (sigmaKerrY a r y * s2Kerr y)
  | 3, 3 => y * s2Kerr y * ((r ^ 2 + a ^ 2) * sigmaKerrY a r y ^ 2 +
      2 * G * M * a ^ 2 * r * s2Kerr y * ((r ^ 2 + a ^ 2) + sigmaKerrY a r y)) /
      sigmaKerrY a r y ^ 3
  | _, _ => 0

/-- Kerr Christoffel entries `Gamma^3_{mu nu}`. -/
noncomputable def gammaKerrY_3 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 => G * M * a * (r ^ 2 - a ^ 2 * y ^ 2) / (sigmaKerrY a r y ^ 2 * deltaKerr G M a r)
  | 0, 2 | 2, 0 => 2 * G * M * a * r * y / (sigmaKerrY a r y ^ 2 * s2Kerr y)
  | 1, 3 | 3, 1 => (r * sigmaKerrY a r y * (sigmaKerrY a r y - 2 * G * M * r) -
      G * M * a ^ 2 * s2Kerr y * (r ^ 2 - a ^ 2 * y ^ 2)) /
      (sigmaKerrY a r y ^ 2 * deltaKerr G M a r)
  | 2, 3 | 3, 2 => -y * (sigmaKerrY a r y ^ 2 + 2 * G * M * a ^ 2 * r * s2Kerr y) /
      (sigmaKerrY a r y ^ 2 * s2Kerr y)
  | _, _ => 0

/-- Exact `64`-component Boyer-Lindquist Christoffel connection `Gamma^lam_{mu nu}` of `gKerrY`. -/
noncomputable def gammaKerrY (G M a r y : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.of (gammaKerrY_0 G M a r y)
  | 1 => Matrix.of (gammaKerrY_1 G M a r y)
  | 2 => Matrix.of (gammaKerrY_2 G M a r y)
  | 3 => Matrix.of (gammaKerrY_3 G M a r y)

/-- Radial partial derivatives `d_r Gamma^0_{mu nu}`. -/
noncomputable def dgammaKerrY_r0 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r
      let K1 := r ^ 2 - a ^ 2 * y ^ 2; let R2 := r ^ 2 + a ^ 2; let dDe := 2 * r - 2 * G * M
      ((2 * G * M * r * (R2 + K1)) * S * De - (G * M * R2 * K1) * (4 * r * De + dDe * S)) /
        (S ^ 3 * De ^ 2)
  | 0, 2 | 2, 0 =>
      let S := sigmaKerrY a r y
      ((2 * G * M * a ^ 2 * y) * S - 4 * r * (2 * G * M * a ^ 2 * r * y)) / S ^ 3
  | 1, 3 | 3, 1 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let dDe := 2 * r - 2 * G * M
      let N := -G * M * a * s * (r ^ 2 * (3 * r ^ 2 + a ^ 2) + a ^ 2 * y ^ 2 * (r ^ 2 - a ^ 2))
      let Nr := -G * M * a * s * (2 * r * (6 * r ^ 2 + a ^ 2) + 2 * a ^ 2 * r * y ^ 2)
      (Nr * S * De - N * (4 * r * De + dDe * S)) / (S ^ 3 * De ^ 2)
  | 2, 3 | 3, 2 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y
      ((-2 * G * M * a ^ 3 * y * s) * S - 4 * r * (-2 * G * M * a ^ 3 * r * y * s)) / S ^ 3
  | _, _ => 0

/-- Radial partial derivatives `d_r Gamma^1_{mu nu}`. -/
noncomputable def dgammaKerrY_r1 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r
      let K1 := r ^ 2 - a ^ 2 * y ^ 2; let dDe := 2 * r - 2 * G * M
      ((G * M * (dDe * K1 + 2 * r * De)) * S - 6 * r * (G * M * De * K1)) / S ^ 4
  | 0, 3 | 3, 0 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let K1 := r ^ 2 - a ^ 2 * y ^ 2; let dDe := 2 * r - 2 * G * M
      ((-G * M * a * s * (dDe * K1 + 2 * r * De)) * S -
        6 * r * (-G * M * a * De * s * K1)) / S ^ 4
  | 1, 1 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let K1 := r ^ 2 - a ^ 2 * y ^ 2; let dDe := 2 * r - 2 * G * M
      ((a ^ 2 * s - 2 * G * M * r) * S * De -
        (r * a ^ 2 * s - G * M * K1) * (2 * r * De + dDe * S)) / (S ^ 2 * De ^ 2)
  | 1, 2 | 2, 1 =>
      let S := sigmaKerrY a r y
      (-(2 * r * (a ^ 2 * y)) / S ^ 2)
  | 2, 2 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let dDe := 2 * r - 2 * G * M
      (-(De + r * dDe) * S - 2 * r * (-r * De)) / (S ^ 2 * s)
  | 3, 3 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let K1 := r ^ 2 - a ^ 2 * y ^ 2; let dDe := 2 * r - 2 * G * M
      let N := -De * s * (r * S ^ 2 - G * M * a ^ 2 * s * K1)
      let Nr := -s * (dDe * (r * S ^ 2 - G * M * a ^ 2 * s * K1) +
        De * (S ^ 2 + 4 * r ^ 2 * S - 2 * G * M * a ^ 2 * r * s))
      (Nr * S - 6 * r * N) / S ^ 4
  | _, _ => 0

/-- Radial partial derivatives `d_r Gamma^2_{mu nu}`. -/
noncomputable def dgammaKerrY_r2 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y
      ((2 * G * M * a ^ 2 * y * s) * S - 6 * r * (2 * G * M * a ^ 2 * r * y * s)) / S ^ 4
  | 0, 3 | 3, 0 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y; let R2 := r ^ 2 + a ^ 2
      ((-2 * G * M * a * y * s * (R2 + 2 * r ^ 2)) * S -
        6 * r * (-2 * G * M * a * r * y * R2 * s)) / S ^ 4
  | 1, 1 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let dDe := 2 * r - 2 * G * M
      (-((-a ^ 2 * y * s) * (2 * r * De + dDe * S)) / (S ^ 2 * De ^ 2))
  | 1, 2 | 2, 1 =>
      let S := sigmaKerrY a r y
      (S - 2 * r * r) / S ^ 2
  | 2, 2 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y; let R2 := r ^ 2 + a ^ 2
      ((2 * r * y) * S - 2 * r * (y * R2)) / (S ^ 2 * s)
  | 3, 3 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y; let R2 := r ^ 2 + a ^ 2
      let N := y * s * (R2 * S ^ 2 + 2 * G * M * a ^ 2 * r * s * (R2 + S))
      let Nr := y * s * (2 * r * S ^ 2 + 4 * r * R2 * S + 2 * G * M * a ^ 2 * s * (R2 + S) +
        8 * G * M * a ^ 2 * r ^ 2 * s)
      (Nr * S - 6 * r * N) / S ^ 4
  | _, _ => 0

/-- Radial partial derivatives `d_r Gamma^3_{mu nu}`. -/
noncomputable def dgammaKerrY_r3 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r
      let K1 := r ^ 2 - a ^ 2 * y ^ 2; let dDe := 2 * r - 2 * G * M
      ((2 * G * M * a * r) * S * De - (G * M * a * K1) * (4 * r * De + dDe * S)) /
        (S ^ 3 * De ^ 2)
  | 0, 2 | 2, 0 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y
      ((2 * G * M * a * y) * S - 4 * r * (2 * G * M * a * r * y)) / (S ^ 3 * s)
  | 1, 3 | 3, 1 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let K1 := r ^ 2 - a ^ 2 * y ^ 2; let dDe := 2 * r - 2 * G * M
      let N := r * S * (S - 2 * G * M * r) - G * M * a ^ 2 * s * K1
      let Nr := S * (S - 2 * G * M * r) + r * 2 * r * (S - 2 * G * M * r) +
        r * S * (2 * r - 2 * G * M) - 2 * G * M * a ^ 2 * r * s
      (Nr * S * De - N * (4 * r * De + dDe * S)) / (S ^ 3 * De ^ 2)
  | 2, 3 | 3, 2 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y
      let N := -y * (S ^ 2 + 2 * G * M * a ^ 2 * r * s)
      let Nr := -y * (4 * r * S + 2 * G * M * a ^ 2 * s)
      (Nr * S - 4 * r * N) / (S ^ 3 * s)
  | _, _ => 0

/-- Polar partial derivatives `d_y Gamma^0_{mu nu}`. -/
noncomputable def dgammaKerrY_y0 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r
      let K1 := r ^ 2 - a ^ 2 * y ^ 2; let R2 := r ^ 2 + a ^ 2
      ((-2 * G * M * a ^ 2 * R2 * y) * S - 4 * a ^ 2 * y * (G * M * R2 * K1)) / (S ^ 3 * De)
  | 0, 2 | 2, 0 =>
      let S := sigmaKerrY a r y
      ((2 * G * M * a ^ 2 * r) * S - 4 * a ^ 2 * y * (2 * G * M * a ^ 2 * r * y)) / S ^ 3
  | 1, 3 | 3, 1 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let N := -G * M * a * s * (r ^ 2 * (3 * r ^ 2 + a ^ 2) + a ^ 2 * y ^ 2 * (r ^ 2 - a ^ 2))
      let Ny := -G * M * a * (-2 * y * (r ^ 2 * (3 * r ^ 2 + a ^ 2) + a ^ 2 * y ^ 2 * (r ^ 2 - a ^ 2)) +
        s * (2 * a ^ 2 * y * (r ^ 2 - a ^ 2)))
      (Ny * S - 4 * a ^ 2 * y * N) / (S ^ 3 * De)
  | 2, 3 | 3, 2 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y
      ((-2 * G * M * a ^ 3 * r * (1 - 3 * y ^ 2)) * S -
        4 * a ^ 2 * y * (-2 * G * M * a ^ 3 * r * y * s)) / S ^ 3
  | _, _ => 0

/-- Polar partial derivatives `d_y Gamma^1_{mu nu}`. -/
noncomputable def dgammaKerrY_y1 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let K1 := r ^ 2 - a ^ 2 * y ^ 2
      ((-2 * G * M * a ^ 2 * De * y) * S - 6 * a ^ 2 * y * (G * M * De * K1)) / S ^ 4
  | 0, 3 | 3, 0 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let K1 := r ^ 2 - a ^ 2 * y ^ 2
      ((-G * M * a * De * (-2 * y * K1 - 2 * a ^ 2 * y * s)) * S -
        6 * a ^ 2 * y * (-G * M * a * De * s * K1)) / S ^ 4
  | 1, 1 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let K1 := r ^ 2 - a ^ 2 * y ^ 2
      ((-2 * a ^ 2 * r * y + 2 * G * M * a ^ 2 * y) * S -
        2 * a ^ 2 * y * (r * a ^ 2 * s - G * M * K1)) / (S ^ 2 * De)
  | 1, 2 | 2, 1 =>
      let S := sigmaKerrY a r y
      (a ^ 2 * S - 2 * a ^ 2 * y * (a ^ 2 * y)) / S ^ 2
  | 2, 2 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      (-((-r * De) * (2 * a ^ 2 * y * s - 2 * y * S)) / (S ^ 2 * s ^ 2))
  | 3, 3 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let K1 := r ^ 2 - a ^ 2 * y ^ 2
      let N := -De * s * (r * S ^ 2 - G * M * a ^ 2 * s * K1)
      let Ny := -De * (-2 * y * (r * S ^ 2 - G * M * a ^ 2 * s * K1) +
        s * (4 * a ^ 2 * r * y * S + 2 * G * M * a ^ 2 * y * K1 + 2 * G * M * a ^ 4 * y * s))
      (Ny * S - 6 * a ^ 2 * y * N) / S ^ 4
  | _, _ => 0

/-- Polar partial derivatives `d_y Gamma^2_{mu nu}`. -/
noncomputable def dgammaKerrY_y2 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y
      ((2 * G * M * a ^ 2 * r * (1 - 3 * y ^ 2)) * S -
        6 * a ^ 2 * y * (2 * G * M * a ^ 2 * r * y * s)) / S ^ 4
  | 0, 3 | 3, 0 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y; let R2 := r ^ 2 + a ^ 2
      ((-2 * G * M * a * r * R2 * (1 - 3 * y ^ 2)) * S -
        6 * a ^ 2 * y * (-2 * G * M * a * r * y * R2 * s)) / S ^ 4
  | 1, 1 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      ((-a ^ 2 * (1 - 3 * y ^ 2)) * S - 2 * a ^ 2 * y * (-a ^ 2 * y * s)) / (S ^ 2 * De)
  | 1, 2 | 2, 1 =>
      let S := sigmaKerrY a r y
      (-(2 * a ^ 2 * y * r) / S ^ 2)
  | 2, 2 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y; let R2 := r ^ 2 + a ^ 2
      (R2 * S * s - (y * R2) * (2 * a ^ 2 * y * s - 2 * y * S)) / (S ^ 2 * s ^ 2)
  | 3, 3 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y; let R2 := r ^ 2 + a ^ 2
      let N := y * s * (R2 * S ^ 2 + 2 * G * M * a ^ 2 * r * s * (R2 + S))
      let Ny := (1 - 3 * y ^ 2) * (R2 * S ^ 2 + 2 * G * M * a ^ 2 * r * s * (R2 + S)) +
        y * s * (4 * a ^ 2 * y * R2 * S + 2 * G * M * a ^ 2 * r * (-2 * y * (R2 + S) + 2 * a ^ 2 * y * s))
      (Ny * S - 6 * a ^ 2 * y * N) / S ^ 4
  | _, _ => 0

/-- Polar partial derivatives `d_y Gamma^3_{mu nu}`. -/
noncomputable def dgammaKerrY_y3 (G M a r y : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let K1 := r ^ 2 - a ^ 2 * y ^ 2
      ((-2 * G * M * a ^ 3 * y) * S - 4 * a ^ 2 * y * (G * M * a * K1)) / (S ^ 3 * De)
  | 0, 2 | 2, 0 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y
      ((2 * G * M * a * r) * S * s - (2 * G * M * a * r * y) * (4 * a ^ 2 * y * s - 2 * y * S)) /
        (S ^ 3 * s ^ 2)
  | 1, 3 | 3, 1 =>
      let S := sigmaKerrY a r y; let De := deltaKerr G M a r; let s := s2Kerr y
      let K1 := r ^ 2 - a ^ 2 * y ^ 2
      let N := r * S * (S - 2 * G * M * r) - G * M * a ^ 2 * s * K1
      let Ny := r * (2 * a ^ 2 * y * (S - 2 * G * M * r) + S * (2 * a ^ 2 * y)) -
        G * M * a ^ 2 * (-2 * y * K1 - 2 * a ^ 2 * y * s)
      (Ny * S - 4 * a ^ 2 * y * N) / (S ^ 3 * De)
  | 2, 3 | 3, 2 =>
      let S := sigmaKerrY a r y; let s := s2Kerr y
      let N := -y * (S ^ 2 + 2 * G * M * a ^ 2 * r * s)
      let Ny := -(S ^ 2 + 2 * G * M * a ^ 2 * r * s) - y * (4 * a ^ 2 * y * S - 4 * G * M * a ^ 2 * r * y)
      (Ny * S * s - N * (4 * a ^ 2 * y * s - 2 * y * S)) / (S ^ 3 * s ^ 2)
  | _, _ => 0

/-- Exact `256`-component coordinate partial derivatives `d_alpha (gammaKerrY)^{lam}_{mu nu}` (`0` for `alpha = 0, 3`). -/
noncomputable def dgammaKerrY (G M a r y : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, _ => 0
  | 1, 0 => Matrix.of (dgammaKerrY_r0 G M a r y)
  | 1, 1 => Matrix.of (dgammaKerrY_r1 G M a r y)
  | 1, 2 => Matrix.of (dgammaKerrY_r2 G M a r y)
  | 1, 3 => Matrix.of (dgammaKerrY_r3 G M a r y)
  | 2, 0 => Matrix.of (dgammaKerrY_y0 G M a r y)
  | 2, 1 => Matrix.of (dgammaKerrY_y1 G M a r y)
  | 2, 2 => Matrix.of (dgammaKerrY_y2 G M a r y)
  | 2, 3 => Matrix.of (dgammaKerrY_y3 G M a r y)
  | 3, _ => 0

/-- Horizon null Killing generator `xi_H = d_t + Omega_H d_phi`. -/
noncomputable def xiKerr (G M a : ℝ) : Fin 4 → ℝ :=
  ![1, 0, 0, omegaHKerr G M a]

private lemma gKerrY_mul_inv (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    gKerrY G M a r y * gKerrYInv G M a r y = 1 := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mul_apply, gKerrY, gKerrYInv, Fin.sum_univ_four]
  all_goals field_simp [hS, hDe, hs]
  all_goals simp only [sigmaKerrY, deltaKerr, s2Kerr]
  all_goals ring

private lemma gKerrY_det (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    (gKerrY G M a r y).det = -(sigmaKerrY a r y) ^ 2 := by
  rw [det_fin4_kerr]
  simp only [gKerrY, Matrix.of_apply]
  field_simp [hS, hDe, hs]
  simp only [sigmaKerrY, deltaKerr, s2Kerr]
  ring

private lemma dgKerrY_hasDerivAt_all (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    (∀ mu nu : Fin 4,
      HasDerivAt (fun ρ => gKerrY G M a ρ y mu nu) (dgKerrY G M a r y 1 mu nu) r) ∧
    (∀ mu nu : Fin 4,
      HasDerivAt (fun η => gKerrY G M a r η mu nu) (dgKerrY G M a r y 2 mu nu) y) := by
  have hid_r : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hid_y : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_r : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid_r.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hDe_r : HasDerivAt (fun ρ => deltaKerr G M a ρ) (2 * r - 2 * G * M) r := by
    have h1 := (hid_r.fun_pow 2).fun_sub (hid_r.const_mul (2 * G * M))
    have h2 := h1.add_const (a ^ 2)
    refine h2.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hf_r : HasDerivAt (fun ρ => 2 * G * M * ρ / sigmaKerrY a ρ y)
      (2 * G * M * (a ^ 2 * y ^ 2 - r ^ 2) / sigmaKerrY a r y ^ 2) r := by
    have hq := (hid_r.const_mul (2 * G * M)).fun_div hS_r hS
    refine hq.congr_deriv ?_
    simp only [sigmaKerrY]
    field_simp [hS]; ring
  have hS_y : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h1 := ((hid_y.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h1.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hs_y : HasDerivAt (fun η => s2Kerr η) (-2 * y) y := by
    have h := (hid_y.fun_pow 2).const_sub 1
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]
  have hf_y : HasDerivAt (fun η => 2 * G * M * r / sigmaKerrY a r η)
      (-4 * G * M * a ^ 2 * r * y / sigmaKerrY a r y ^ 2) y := by
    have hq := (hasDerivAt_const y (2 * G * M * r)).fun_div hS_y hS
    refine hq.congr_deriv ?_
    ring
  refine ⟨?_, ?_⟩
  · intro mu nu
    have h00 : HasDerivAt (fun ρ => -(1 - 2 * G * M * ρ / sigmaKerrY a ρ y))
        (dgKerrY G M a r y 1 0 0) r := by
      refine (hf_r.const_sub 1 |>.fun_neg).congr_deriv ?_
      simp [dgKerrY, dgKerrY_r]
    have h03 : HasDerivAt (fun ρ => -2 * G * M * a * ρ * s2Kerr y / sigmaKerrY a ρ y)
        (dgKerrY G M a r y 1 0 3) r := by
      refine ((hf_r.const_mul (-a * s2Kerr y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ρ => by ring)).congr_deriv ?_
      simp [dgKerrY, dgKerrY_r]
    have h11 : HasDerivAt (fun ρ => sigmaKerrY a ρ y / deltaKerr G M a ρ)
        (dgKerrY G M a r y 1 1 1) r := by
      refine (hS_r.fun_div hDe_r hDe).congr_deriv ?_
      simp [dgKerrY, dgKerrY_r]
    have h22 : HasDerivAt (fun ρ => sigmaKerrY a ρ y / s2Kerr y)
        (dgKerrY G M a r y 1 2 2) r := by
      refine (hS_r.div_const (s2Kerr y)).congr_deriv ?_
      simp [dgKerrY, dgKerrY_r]
    have h33 : HasDerivAt
        (fun ρ => ((ρ ^ 2 + a ^ 2) ^ 2 - a ^ 2 * deltaKerr G M a ρ * s2Kerr y) *
          s2Kerr y / sigmaKerrY a ρ y)
        (dgKerrY G M a r y 1 3 3) r := by
      have hev_S : ∀ᶠ ρ in nhds r, sigmaKerrY a ρ y ≠ 0 :=
        (show Continuous (fun ρ => sigmaKerrY a ρ y) by unfold sigmaKerrY; continuity).continuousAt.eventually_ne hS
      have hrew : (fun ρ => ((ρ ^ 2 + a ^ 2) ^ 2 - a ^ 2 * deltaKerr G M a ρ * s2Kerr y) *
          s2Kerr y / sigmaKerrY a ρ y) =ᶠ[nhds r]
          (fun ρ => (ρ ^ 2 + a ^ 2 + a ^ 2 * s2Kerr y * (2 * G * M * ρ / sigmaKerrY a ρ y)) *
            s2Kerr y) := by
        filter_upwards [hev_S] with ρ hSρ
        simp only [sigmaKerrY, deltaKerr, s2Kerr] at hSρ ⊢
        field_simp [hSρ]; ring
      have hR2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 + a ^ 2) (2 * r) r := by
        have h := (hid_r.fun_pow 2).add_const (a ^ 2)
        refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
      have hd := ((hR2.fun_add (hf_r.const_mul (a ^ 2 * s2Kerr y))).mul_const (s2Kerr y))
      refine (hd.congr_of_eventuallyEq hrew).congr_deriv ?_
      simp [dgKerrY, dgKerrY_r]
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp only [gKerrY, Matrix.of_apply] <;>
      first
      | exact (hasDerivAt_const r (0 : ℝ)).congr_deriv (by simp [dgKerrY, dgKerrY_r])
      | exact h00
      | exact h03
      | exact h11
      | exact h22
      | exact h33
  · intro mu nu
    have h00 : HasDerivAt (fun η => -(1 - 2 * G * M * r / sigmaKerrY a r η))
        (dgKerrY G M a r y 2 0 0) y := by
      refine (hf_y.const_sub 1 |>.fun_neg).congr_deriv ?_
      simp [dgKerrY, dgKerrY_y]
    have h03 : HasDerivAt (fun η => -2 * G * M * a * r * s2Kerr η / sigmaKerrY a r η)
        (dgKerrY G M a r y 2 0 3) y := by
      have hnum : HasDerivAt (fun η => -2 * G * M * a * r * s2Kerr η)
          (-2 * G * M * a * r * (-2 * y)) y := hs_y.const_mul (-2 * G * M * a * r)
      have hq := hnum.fun_div hS_y hS
      refine hq.congr_deriv ?_
      simp [dgKerrY, dgKerrY_y, sigmaKerrY, s2Kerr]
      field_simp [hS]
    have h11 : HasDerivAt (fun η => sigmaKerrY a r η / deltaKerr G M a r)
        (dgKerrY G M a r y 2 1 1) y := by
      refine (hS_y.div_const (deltaKerr G M a r)).congr_deriv ?_
      simp [dgKerrY, dgKerrY_y]
    have h22 : HasDerivAt (fun η => sigmaKerrY a r η / s2Kerr η)
        (dgKerrY G M a r y 2 2 2) y := by
      have hq := hS_y.fun_div hs_y hs
      refine hq.congr_deriv ?_
      simp [dgKerrY, dgKerrY_y, sigmaKerrY, s2Kerr]
      field_simp [hs]; ring
    have h33 : HasDerivAt
        (fun η => ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * deltaKerr G M a r * s2Kerr η) *
          s2Kerr η / sigmaKerrY a r η)
        (dgKerrY G M a r y 2 3 3) y := by
      have hev_S : ∀ᶠ η in nhds y, sigmaKerrY a r η ≠ 0 :=
        (show Continuous (fun η => sigmaKerrY a r η) by unfold sigmaKerrY; continuity).continuousAt.eventually_ne hS
      have hrew : (fun η => ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * deltaKerr G M a r * s2Kerr η) *
          s2Kerr η / sigmaKerrY a r η) =ᶠ[nhds y]
          (fun η => (r ^ 2 + a ^ 2) * s2Kerr η +
            a ^ 2 * s2Kerr η ^ 2 * (2 * G * M * r / sigmaKerrY a r η)) := by
        filter_upwards [hev_S] with η hSη
        simp only [sigmaKerrY, deltaKerr, s2Kerr] at hSη ⊢
        field_simp [hSη]; ring
      have ht1 := hs_y.const_mul (r ^ 2 + a ^ 2)
      have hs2 := (hs_y.fun_pow 2).const_mul (a ^ 2)
      have ht2 := hs2.fun_mul hf_y
      have hcomb := ht1.fun_add ht2
      refine (hcomb.congr_of_eventuallyEq hrew).congr_deriv ?_
      simp [dgKerrY, dgKerrY_y, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
      simp only [gKerrY, Matrix.of_apply] <;>
      first
      | exact (hasDerivAt_const y (0 : ℝ)).congr_deriv (by simp [dgKerrY, dgKerrY_y])
      | exact h00
      | exact h03
      | exact h11
      | exact h22
      | exact h33

private lemma koszul4_kerr_0 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) :
    ∀ mu nu : Fin 4,
      koszul4 (gKerrYInv G M a r y) (dgKerrY G M a r y) 0 mu nu =
        gammaKerrY G M a r y 0 mu nu := by
  intro mu nu
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp [koszul4, Fin.sum_univ_four, gKerrYInv, dgKerrY, dgKerrY_r, dgKerrY_y,
      gammaKerrY, gammaKerrY_0]
  all_goals field_simp [hS, hDe]
  all_goals (try simp only [sigmaKerrY, deltaKerr, s2Kerr])
  all_goals ring

private lemma koszul4_kerr_1 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      koszul4 (gKerrYInv G M a r y) (dgKerrY G M a r y) 1 mu nu =
        gammaKerrY G M a r y 1 mu nu := by
  intro mu nu
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp [koszul4, Fin.sum_univ_four, gKerrYInv, dgKerrY, dgKerrY_r, dgKerrY_y,
      gammaKerrY, gammaKerrY_1]
  all_goals field_simp [hS, hDe, hs]
  all_goals (try simp only [sigmaKerrY, deltaKerr, s2Kerr])
  all_goals ring

private lemma koszul4_kerr_2 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      koszul4 (gKerrYInv G M a r y) (dgKerrY G M a r y) 2 mu nu =
        gammaKerrY G M a r y 2 mu nu := by
  intro mu nu
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp [koszul4, Fin.sum_univ_four, gKerrYInv, dgKerrY, dgKerrY_r, dgKerrY_y,
      gammaKerrY, gammaKerrY_2]
  all_goals field_simp [hS, hDe, hs]
  all_goals (try simp only [sigmaKerrY, s2Kerr])
  all_goals ring

private lemma koszul4_kerr_3 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      koszul4 (gKerrYInv G M a r y) (dgKerrY G M a r y) 3 mu nu =
        gammaKerrY G M a r y 3 mu nu := by
  intro mu nu
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    simp [koszul4, Fin.sum_univ_four, gKerrYInv, dgKerrY, dgKerrY_r, dgKerrY_y,
      gammaKerrY, gammaKerrY_3]
  all_goals field_simp [hS, hDe, hs]
  all_goals (try simp only [sigmaKerrY, deltaKerr, s2Kerr])
  all_goals ring

private lemma kerr_r_quot_S1 {N : ℝ → ℝ} {N' a r y c : ℝ}
    (hN : HasDerivAt N N' r) (hS : sigmaKerrY a r y ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun ρ => N ρ / (sigmaKerrY a ρ y * c))
      ((N' * sigmaKerrY a r y - 2 * r * N r) / (sigmaKerrY a r y ^ 2 * c)) r := by
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hS_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hq := hN.fun_div (hS_d.mul_const c) (mul_ne_zero hS hc)
  refine hq.congr_deriv ?_
  field_simp [hS, hc]

private lemma kerr_r_quot_S2 {N : ℝ → ℝ} {N' a r y c : ℝ}
    (hN : HasDerivAt N N' r) (hS : sigmaKerrY a r y ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun ρ => N ρ / (sigmaKerrY a ρ y ^ 2 * c))
      ((N' * sigmaKerrY a r y - 4 * r * N r) / (sigmaKerrY a r y ^ 3 * c)) r := by
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hS_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hS2_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y ^ 2 * c)
      (4 * r * sigmaKerrY a r y * c) r := by
    have h := (hS_d.fun_mul hS_d).mul_const c
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv ?_
    ring
  have hq := hN.fun_div hS2_d (mul_ne_zero (pow_ne_zero 2 hS) hc)
  refine hq.congr_deriv ?_
  field_simp [hS, hc]

private lemma kerr_r_quot_S3 {N : ℝ → ℝ} {N' a r y : ℝ}
    (hN : HasDerivAt N N' r) (hS : sigmaKerrY a r y ≠ 0) :
    HasDerivAt (fun ρ => N ρ / sigmaKerrY a ρ y ^ 3)
      ((N' * sigmaKerrY a r y - 6 * r * N r) / sigmaKerrY a r y ^ 4) r := by
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hS_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hS3_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y ^ 3)
      (6 * r * sigmaKerrY a r y ^ 2) r := by
    have h := hS_d.fun_pow 3
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hq := hN.fun_div hS3_d (pow_ne_zero 3 hS)
  refine hq.congr_deriv ?_
  field_simp [hS]

private lemma kerr_r_quot_S1De {N : ℝ → ℝ} {N' G M a r y : ℝ}
    (hN : HasDerivAt N N' r) (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) :
    HasDerivAt (fun ρ => N ρ / (sigmaKerrY a ρ y * deltaKerr G M a ρ))
      ((N' * sigmaKerrY a r y * deltaKerr G M a r -
          N r * (2 * r * deltaKerr G M a r + (2 * r - 2 * G * M) * sigmaKerrY a r y)) /
        (sigmaKerrY a r y ^ 2 * deltaKerr G M a r ^ 2)) r := by
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hS_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hDe_d : HasDerivAt (fun ρ => deltaKerr G M a ρ) (2 * r - 2 * G * M) r := by
    have h := ((hid.fun_pow 2).fun_sub (hid.const_mul (2 * G * M))).add_const (a ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hq := hN.fun_div (hS_d.fun_mul hDe_d) (mul_ne_zero hS hDe)
  refine hq.congr_deriv ?_
  field_simp [hS, hDe]

private lemma kerr_r_quot_S2De {N : ℝ → ℝ} {N' G M a r y : ℝ}
    (hN : HasDerivAt N N' r) (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) :
    HasDerivAt (fun ρ => N ρ / (sigmaKerrY a ρ y ^ 2 * deltaKerr G M a ρ))
      ((N' * sigmaKerrY a r y * deltaKerr G M a r -
          N r * (4 * r * deltaKerr G M a r + (2 * r - 2 * G * M) * sigmaKerrY a r y)) /
        (sigmaKerrY a r y ^ 3 * deltaKerr G M a r ^ 2)) r := by
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hS_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hS2_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y ^ 2) (4 * r * sigmaKerrY a r y) r := by
    have h := hS_d.fun_pow 2
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hDe_d : HasDerivAt (fun ρ => deltaKerr G M a ρ) (2 * r - 2 * G * M) r := by
    have h := ((hid.fun_pow 2).fun_sub (hid.const_mul (2 * G * M))).add_const (a ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hq := hN.fun_div (hS2_d.fun_mul hDe_d) (mul_ne_zero (pow_ne_zero 2 hS) hDe)
  refine hq.congr_deriv ?_
  field_simp [hS, hDe]

private lemma kerr_y_quot_S1 {N : ℝ → ℝ} {N' a r y c : ℝ}
    (hN : HasDerivAt N N' y) (hS : sigmaKerrY a r y ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun η => N η / (sigmaKerrY a r η * c))
      ((N' * sigmaKerrY a r y - 2 * a ^ 2 * y * N y) / (sigmaKerrY a r y ^ 2 * c)) y := by
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_d : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hq := hN.fun_div (hS_d.mul_const c) (mul_ne_zero hS hc)
  refine hq.congr_deriv ?_
  field_simp [hS, hc]

private lemma kerr_y_quot_S2 {N : ℝ → ℝ} {N' a r y c : ℝ}
    (hN : HasDerivAt N N' y) (hS : sigmaKerrY a r y ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun η => N η / (sigmaKerrY a r η ^ 2 * c))
      ((N' * sigmaKerrY a r y - 4 * a ^ 2 * y * N y) / (sigmaKerrY a r y ^ 3 * c)) y := by
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_d : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hS2_d : HasDerivAt (fun η => sigmaKerrY a r η ^ 2 * c)
      (4 * a ^ 2 * y * sigmaKerrY a r y * c) y := by
    have h := (hS_d.fun_mul hS_d).mul_const c
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv ?_
    ring
  have hq := hN.fun_div hS2_d (mul_ne_zero (pow_ne_zero 2 hS) hc)
  refine hq.congr_deriv ?_
  field_simp [hS, hc]

private lemma kerr_y_quot_S3 {N : ℝ → ℝ} {N' a r y : ℝ}
    (hN : HasDerivAt N N' y) (hS : sigmaKerrY a r y ≠ 0) :
    HasDerivAt (fun η => N η / sigmaKerrY a r η ^ 3)
      ((N' * sigmaKerrY a r y - 6 * a ^ 2 * y * N y) / sigmaKerrY a r y ^ 4) y := by
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_d : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hS3_d : HasDerivAt (fun η => sigmaKerrY a r η ^ 3)
      (6 * a ^ 2 * y * sigmaKerrY a r y ^ 2) y := by
    have h := hS_d.fun_pow 3
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hq := hN.fun_div hS3_d (pow_ne_zero 3 hS)
  refine hq.congr_deriv ?_
  field_simp [hS]

private lemma kerr_y_quot_S1s {N : ℝ → ℝ} {N' a r y : ℝ}
    (hN : HasDerivAt N N' y) (hS : sigmaKerrY a r y ≠ 0) (hs : s2Kerr y ≠ 0) :
    HasDerivAt (fun η => N η / (sigmaKerrY a r η * s2Kerr η))
      ((N' * sigmaKerrY a r y * s2Kerr y -
          N y * (2 * a ^ 2 * y * s2Kerr y - 2 * y * sigmaKerrY a r y)) /
        (sigmaKerrY a r y ^ 2 * s2Kerr y ^ 2)) y := by
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_d : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hs_d : HasDerivAt (fun η => s2Kerr η) (-2 * y) y := by
    have h := (hid.fun_pow 2).const_sub 1
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]
  have hq := hN.fun_div (hS_d.fun_mul hs_d) (mul_ne_zero hS hs)
  refine hq.congr_deriv ?_
  field_simp [hS, hs]; ring

private lemma kerr_y_quot_S2s {N : ℝ → ℝ} {N' a r y : ℝ}
    (hN : HasDerivAt N N' y) (hS : sigmaKerrY a r y ≠ 0) (hs : s2Kerr y ≠ 0) :
    HasDerivAt (fun η => N η / (sigmaKerrY a r η ^ 2 * s2Kerr η))
      ((N' * sigmaKerrY a r y * s2Kerr y -
          N y * (4 * a ^ 2 * y * s2Kerr y - 2 * y * sigmaKerrY a r y)) /
        (sigmaKerrY a r y ^ 3 * s2Kerr y ^ 2)) y := by
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_d : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hS2_d : HasDerivAt (fun η => sigmaKerrY a r η ^ 2) (4 * a ^ 2 * y * sigmaKerrY a r y) y := by
    have h := hS_d.fun_pow 2
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]; ring
  have hs_d : HasDerivAt (fun η => s2Kerr η) (-2 * y) y := by
    have h := (hid.fun_pow 2).const_sub 1
    refine h.congr_deriv ?_
    simp [Nat.cast_ofNat]
  have hq := hN.fun_div (hS2_d.fun_mul hs_d) (mul_ne_zero (pow_ne_zero 2 hS) hs)
  refine hq.congr_deriv ?_
  field_simp [hS, hs]; ring

private lemma gammaKerrY_hasDerivAt_r_lam0 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) :
    ∀ mu nu : Fin 4,
      HasDerivAt (fun ρ => gammaKerrY G M a ρ y 0 mu nu) (dgammaKerrY G M a r y 1 0 mu nu) r := by
  intro mu nu
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hR2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 + a ^ 2) (2 * r) r := by
    simpa [Nat.cast_ofNat] using (hid.fun_pow 2).add_const (a ^ 2)
  have hK : HasDerivAt (fun ρ : ℝ => ρ ^ 2 - a ^ 2 * y ^ 2) (2 * r) r := by
    simpa [Nat.cast_ofNat] using (hid.fun_pow 2).sub_const (a ^ 2 * y ^ 2)
  have h001 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 0 0 1) (dgammaKerrY G M a r y 1 0 0 1) r := by
    have hN := (hR2.fun_mul hK).const_mul (G * M)
    have hq := kerr_r_quot_S2De (G := G) (M := M) (a := a) (r := r) (y := y)
      (N' := 2 * G * M * r * (r ^ 2 + a ^ 2 + (r ^ 2 - a ^ 2 * y ^ 2)))
      (hN.congr_deriv (by ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_0, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r0, Matrix.of_apply]; ring
  have h002 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 0 0 2) (dgammaKerrY G M a r y 1 0 0 2) r := by
    have hN := hid.const_mul (2 * G * M * a ^ 2 * y)
    have hq := kerr_r_quot_S2 (c := 1) hN hS one_ne_zero
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_0, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r0, Matrix.of_apply]; ring
  have h013 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 0 1 3) (dgammaKerrY G M a r y 1 0 1 3) r := by
    have h3r : HasDerivAt (fun ρ : ℝ => ρ ^ 2 * (3 * ρ ^ 2 + a ^ 2))
        (2 * r * (6 * r ^ 2 + a ^ 2)) r := by
      have hp := (hid.fun_pow 2).fun_mul (((hid.fun_pow 2).const_mul 3).add_const (a ^ 2))
      refine hp.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hay : HasDerivAt (fun ρ : ℝ => a ^ 2 * y ^ 2 * (ρ ^ 2 - a ^ 2))
        (2 * a ^ 2 * r * y ^ 2) r := by
      have h := ((hid.fun_pow 2).sub_const (a ^ 2)).const_mul (a ^ 2 * y ^ 2)
      refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hN := (h3r.fun_add hay).const_mul (-G * M * a * s2Kerr y)
    have hq := kerr_r_quot_S2De (G := G) (M := M) (a := a) (r := r) (y := y)
      (N' := -G * M * a * s2Kerr y * (2 * r * (6 * r ^ 2 + a ^ 2) + 2 * a ^ 2 * r * y ^ 2))
      (hN.congr_deriv (by ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_0, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_r0, Matrix.of_apply]
  have h023 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 0 2 3) (dgammaKerrY G M a r y 1 0 2 3) r := by
    have hN := hid.const_mul (-2 * G * M * a ^ 3 * y * s2Kerr y)
    have hq := kerr_r_quot_S2 (c := 1) hN hS one_ne_zero
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_0, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r0, Matrix.of_apply]; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    first
    | (refine (hasDerivAt_const r (0 : ℝ)).congr_deriv ?_; simp [dgammaKerrY, dgammaKerrY_r0])
    | exact h001
    | exact h002
    | exact h013
    | exact h023

private lemma gammaKerrY_hasDerivAt_r_lam1 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      HasDerivAt (fun ρ => gammaKerrY G M a ρ y 1 mu nu) (dgammaKerrY G M a r y 1 1 mu nu) r := by
  intro mu nu
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hS_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hDe_d : HasDerivAt (fun ρ => deltaKerr G M a ρ) (2 * r - 2 * G * M) r := by
    have h := ((hid.fun_pow 2).fun_sub (hid.const_mul (2 * G * M))).add_const (a ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hK : HasDerivAt (fun ρ : ℝ => ρ ^ 2 - a ^ 2 * y ^ 2) (2 * r) r := by
    simpa [Nat.cast_ofNat] using (hid.fun_pow 2).sub_const (a ^ 2 * y ^ 2)
  have h100 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 1 0 0) (dgammaKerrY G M a r y 1 1 0 0) r := by
    have hN := (hDe_d.fun_mul hK).const_mul (G * M)
    have hq := kerr_r_quot_S3 (N' := G * M * ((2 * r - 2 * G * M) * (r ^ 2 - a ^ 2 * y ^ 2) +
      2 * r * deltaKerr G M a r)) (hN.congr_deriv (by ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r1, Matrix.of_apply]; ring
  have h103 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 1 0 3) (dgammaKerrY G M a r y 1 1 0 3) r := by
    have hN := (hDe_d.fun_mul hK).const_mul (-G * M * a * s2Kerr y)
    have hq := kerr_r_quot_S3 (N' := -G * M * a * s2Kerr y *
      ((2 * r - 2 * G * M) * (r ^ 2 - a ^ 2 * y ^ 2) + 2 * r * deltaKerr G M a r))
      (hN.congr_deriv (by ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r1, Matrix.of_apply]; ring
  have h111 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 1 1 1) (dgammaKerrY G M a r y 1 1 1 1) r := by
    have hN := (hid.const_mul (a ^ 2 * s2Kerr y)).fun_sub (hK.const_mul (G * M))
    have hq := kerr_r_quot_S1De (N' := a ^ 2 * s2Kerr y - 2 * G * M * r)
      (hN.congr_deriv (by ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r1, Matrix.of_apply]; ring
  have h112 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 1 1 2) (dgammaKerrY G M a r y 1 1 1 2) r := by
    have hN := hasDerivAt_const r (a ^ 2 * y)
    have hq := kerr_r_quot_S1 (c := 1) hN hS one_ne_zero
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r1, Matrix.of_apply]; ring
  have h122 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 1 2 2) (dgammaKerrY G M a r y 1 1 2 2) r := by
    have hN := (hid.fun_neg.fun_mul hDe_d)
    have hq := kerr_r_quot_S1 (c := s2Kerr y)
      (N' := -(deltaKerr G M a r + r * (2 * r - 2 * G * M))) (hN.congr_deriv (by ring)) hS hs
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_r1, Matrix.of_apply]
  have h133 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 1 3 3) (dgammaKerrY G M a r y 1 1 3 3) r := by
    have hS2 : HasDerivAt (fun ρ => sigmaKerrY a ρ y ^ 2) (4 * r * sigmaKerrY a r y) r := by
      refine ((hS_d.fun_mul hS_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    have hlin := ((hid.fun_mul hS2).fun_sub (hK.const_mul (G * M * a ^ 2 * s2Kerr y)))
    have hN := (hDe_d.fun_mul hlin).const_mul (-s2Kerr y)
    have hq := kerr_r_quot_S3
      (N' := -s2Kerr y * ((2 * r - 2 * G * M) * (r * sigmaKerrY a r y ^ 2 - G * M * a ^ 2 * s2Kerr y * (r ^ 2 - a ^ 2 * y ^ 2)) +
        deltaKerr G M a r * (sigmaKerrY a r y ^ 2 + 4 * r ^ 2 * sigmaKerrY a r y - 2 * G * M * a ^ 2 * r * s2Kerr y)))
      (hN.congr_deriv (by ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r1, Matrix.of_apply]; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    first
    | (refine (hasDerivAt_const r (0 : ℝ)).congr_deriv ?_; simp [dgammaKerrY, dgammaKerrY_r1])
    | exact h100
    | exact h103
    | exact h111
    | exact h112
    | exact h122
    | exact h133

private lemma gammaKerrY_hasDerivAt_r_lam2 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      HasDerivAt (fun ρ => gammaKerrY G M a ρ y 2 mu nu) (dgammaKerrY G M a r y 1 2 mu nu) r := by
  intro mu nu
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hS_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hR2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 + a ^ 2) (2 * r) r := by
    simpa [Nat.cast_ofNat] using (hid.fun_pow 2).add_const (a ^ 2)
  have h200 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 2 0 0) (dgammaKerrY G M a r y 1 2 0 0) r := by
    have hN := hid.const_mul (2 * G * M * a ^ 2 * y * s2Kerr y)
    have hq := kerr_r_quot_S3 hN hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r2, Matrix.of_apply]; ring
  have h203 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 2 0 3) (dgammaKerrY G M a r y 1 2 0 3) r := by
    have hN := (hid.fun_mul hR2).const_mul (-2 * G * M * a * y * s2Kerr y)
    have hq := kerr_r_quot_S3 (N' := -2 * G * M * a * y * s2Kerr y * ((r ^ 2 + a ^ 2) + 2 * r ^ 2))
      (hN.congr_deriv (by ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r2, Matrix.of_apply]; ring
  have h211 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 2 1 1) (dgammaKerrY G M a r y 1 2 1 1) r := by
    have hN := hasDerivAt_const r (-a ^ 2 * y * s2Kerr y)
    have hq := kerr_r_quot_S1De (N' := 0) hN hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_r2, Matrix.of_apply]; ring
  have h212 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 2 1 2) (dgammaKerrY G M a r y 1 2 1 2) r := by
    have hq := kerr_r_quot_S1 (c := 1) hid hS one_ne_zero
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r2, Matrix.of_apply]; ring
  have h222 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 2 2 2) (dgammaKerrY G M a r y 1 2 2 2) r := by
    have hN := hR2.const_mul y
    have hq := kerr_r_quot_S1 (c := s2Kerr y) hN hS hs
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_r2, Matrix.of_apply]; ring
  have h233 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 2 3 3) (dgammaKerrY G M a r y 1 2 3 3) r := by
    have hS2 : HasDerivAt (fun ρ => sigmaKerrY a ρ y ^ 2) (4 * r * sigmaKerrY a r y) r := by
      refine ((hS_d.fun_mul hS_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    have hRS2 := hR2.fun_mul hS2
    have hsum_d := hR2.fun_add hS_d
    have hgm_d := (hid.fun_mul hsum_d).const_mul (2 * G * M * a ^ 2 * s2Kerr y)
    have hN := (hRS2.fun_add hgm_d).const_mul (y * s2Kerr y)
    have hq := kerr_r_quot_S3
      (N' := y * s2Kerr y * (2 * r * sigmaKerrY a r y ^ 2 + 4 * r * (r ^ 2 + a ^ 2) * sigmaKerrY a r y +
        2 * G * M * a ^ 2 * s2Kerr y * ((r ^ 2 + a ^ 2) + sigmaKerrY a r y) +
        8 * G * M * a ^ 2 * r ^ 2 * s2Kerr y))
      (hN.congr_deriv (by ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r2, Matrix.of_apply]; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    first
    | (refine (hasDerivAt_const r (0 : ℝ)).congr_deriv ?_; simp [dgammaKerrY, dgammaKerrY_r2])
    | exact h200
    | exact h203
    | exact h211
    | exact h212
    | exact h222
    | exact h233

private lemma gammaKerrY_hasDerivAt_r_lam3 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      HasDerivAt (fun ρ => gammaKerrY G M a ρ y 3 mu nu) (dgammaKerrY G M a r y 1 3 mu nu) r := by
  intro mu nu
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id' r
  have hS_d : HasDerivAt (fun ρ => sigmaKerrY a ρ y) (2 * r) r := by
    have h := (hid.fun_pow 2).add_const (a ^ 2 * y ^ 2)
    refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
  have hK : HasDerivAt (fun ρ : ℝ => ρ ^ 2 - a ^ 2 * y ^ 2) (2 * r) r := by
    simpa [Nat.cast_ofNat] using (hid.fun_pow 2).sub_const (a ^ 2 * y ^ 2)
  have h301 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 3 0 1) (dgammaKerrY G M a r y 1 3 0 1) r := by
    have hN := hK.const_mul (G * M * a)
    have hq := kerr_r_quot_S2De (G := G) (M := M) (a := a) (r := r) (y := y)
      (N' := 2 * G * M * a * r) (hN.congr_deriv (by ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_3, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_r3, Matrix.of_apply]
  have h302 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 3 0 2) (dgammaKerrY G M a r y 1 3 0 2) r := by
    have hN := hid.const_mul (2 * G * M * a * y)
    have hq := kerr_r_quot_S2 (c := s2Kerr y) hN hS hs
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_3, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r3, Matrix.of_apply]; ring
  have h313 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 3 1 3) (dgammaKerrY G M a r y 1 3 1 3) r := by
    have hS2g := hS_d.fun_sub (hid.const_mul (2 * G * M))
    have ht1 := (hid.fun_mul hS_d).fun_mul hS2g
    have hN := ht1.fun_sub (hK.const_mul (G * M * a ^ 2 * s2Kerr y))
    have hq := kerr_r_quot_S2De (G := G) (M := M) (a := a) (r := r) (y := y)
      (N' := sigmaKerrY a r y * (sigmaKerrY a r y - 2 * G * M * r) +
        r * 2 * r * (sigmaKerrY a r y - 2 * G * M * r) +
        r * sigmaKerrY a r y * (2 * r - 2 * G * M) - 2 * G * M * a ^ 2 * r * s2Kerr y)
      (hN.congr_deriv (by ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_3, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_r3, Matrix.of_apply]
  have h323 : HasDerivAt (fun ρ => gammaKerrY G M a ρ y 3 2 3) (dgammaKerrY G M a r y 1 3 2 3) r := by
    have hS2 : HasDerivAt (fun ρ => sigmaKerrY a ρ y ^ 2) (4 * r * sigmaKerrY a r y) r := by
      refine ((hS_d.fun_mul hS_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    have hN := (hS2.fun_add (hid.const_mul (2 * G * M * a ^ 2 * s2Kerr y))).const_mul (-y)
    have hq := kerr_r_quot_S2 (c := s2Kerr y)
      (N' := -y * (4 * r * sigmaKerrY a r y + 2 * G * M * a ^ 2 * s2Kerr y))
      (hN.congr_deriv (by ring)) hS hs
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_3, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_r3, Matrix.of_apply]; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    first
    | (refine (hasDerivAt_const r (0 : ℝ)).congr_deriv ?_; simp [dgammaKerrY, dgammaKerrY_r3])
    | exact h301
    | exact h302
    | exact h313
    | exact h323

private lemma gammaKerrY_hasDerivAt_y_lam0 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) :
    ∀ mu nu : Fin 4,
      HasDerivAt (fun η => gammaKerrY G M a r η 0 mu nu) (dgammaKerrY G M a r y 2 0 mu nu) y := by
  intro mu nu
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hs_d : HasDerivAt (fun η => s2Kerr η) (-2 * y) y := by
    have h := (hid.fun_pow 2).const_sub 1
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hK : HasDerivAt (fun η => r ^ 2 - a ^ 2 * η ^ 2) (-2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_sub (r ^ 2)
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have h001 : HasDerivAt (fun η => gammaKerrY G M a r η 0 0 1) (dgammaKerrY G M a r y 2 0 0 1) y := by
    have hN := hK.const_mul (G * M * (r ^ 2 + a ^ 2))
    have hq := kerr_y_quot_S2 (c := deltaKerr G M a r) hN hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_0, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_y0, Matrix.of_apply]; ring
  have h002 : HasDerivAt (fun η => gammaKerrY G M a r η 0 0 2) (dgammaKerrY G M a r y 2 0 0 2) y := by
    have hN := hid.const_mul (2 * G * M * a ^ 2 * r)
    have hq := kerr_y_quot_S2 (c := 1) hN hS one_ne_zero
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_0, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y0, Matrix.of_apply]; ring
  have h013 : HasDerivAt (fun η => gammaKerrY G M a r η 0 1 3) (dgammaKerrY G M a r y 2 0 1 3) y := by
    have hpoly : HasDerivAt (fun η => r ^ 2 * (3 * r ^ 2 + a ^ 2) + a ^ 2 * η ^ 2 * (r ^ 2 - a ^ 2))
        (2 * a ^ 2 * y * (r ^ 2 - a ^ 2)) y := by
      have h := (((hid.fun_pow 2).const_mul (a ^ 2)).mul_const (r ^ 2 - a ^ 2)).const_add
        (r ^ 2 * (3 * r ^ 2 + a ^ 2))
      refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hN := (hs_d.fun_mul hpoly).const_mul (-G * M * a)
    have hq := kerr_y_quot_S2 (c := deltaKerr G M a r)
      (N' := -G * M * a * (-2 * y * (r ^ 2 * (3 * r ^ 2 + a ^ 2) + a ^ 2 * y ^ 2 * (r ^ 2 - a ^ 2)) +
        s2Kerr y * (2 * a ^ 2 * y * (r ^ 2 - a ^ 2)))) (hN.congr_deriv (by ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_0, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y0, Matrix.of_apply]; ring
  have h023 : HasDerivAt (fun η => gammaKerrY G M a r η 0 2 3) (dgammaKerrY G M a r y 2 0 2 3) y := by
    have hN := (hid.fun_mul hs_d).const_mul (-2 * G * M * a ^ 3 * r)
    have hq := kerr_y_quot_S2 (c := 1) (N' := -2 * G * M * a ^ 3 * r * (1 - 3 * y ^ 2))
      (hN.congr_deriv (by simp only [s2Kerr]; ring)) hS one_ne_zero
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_0, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y0, Matrix.of_apply]; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    first
    | (refine (hasDerivAt_const y (0 : ℝ)).congr_deriv ?_; simp [dgammaKerrY, dgammaKerrY_y0])
    | exact h001
    | exact h002
    | exact h013
    | exact h023

private lemma gammaKerrY_hasDerivAt_y_lam1 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      HasDerivAt (fun η => gammaKerrY G M a r η 1 mu nu) (dgammaKerrY G M a r y 2 1 mu nu) y := by
  intro mu nu
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_d : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hs_d : HasDerivAt (fun η => s2Kerr η) (-2 * y) y := by
    have h := (hid.fun_pow 2).const_sub 1
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hK : HasDerivAt (fun η => r ^ 2 - a ^ 2 * η ^ 2) (-2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_sub (r ^ 2)
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have h100 : HasDerivAt (fun η => gammaKerrY G M a r η 1 0 0) (dgammaKerrY G M a r y 2 1 0 0) y := by
    have hN := hK.const_mul (G * M * deltaKerr G M a r)
    have hq := kerr_y_quot_S3 hN hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_y1, Matrix.of_apply]; ring
  have h103 : HasDerivAt (fun η => gammaKerrY G M a r η 1 0 3) (dgammaKerrY G M a r y 2 1 0 3) y := by
    have hN := (hs_d.fun_mul hK).const_mul (-G * M * a * deltaKerr G M a r)
    have hq := kerr_y_quot_S3
      (N' := -G * M * a * deltaKerr G M a r * (-2 * y * (r ^ 2 - a ^ 2 * y ^ 2) - 2 * a ^ 2 * y * s2Kerr y))
      (hN.congr_deriv (by ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y1, Matrix.of_apply]; ring
  have h111 : HasDerivAt (fun η => gammaKerrY G M a r η 1 1 1) (dgammaKerrY G M a r y 2 1 1 1) y := by
    have hN := (hs_d.const_mul (r * a ^ 2)).fun_sub (hK.const_mul (G * M))
    have hq := kerr_y_quot_S1 (c := deltaKerr G M a r)
      (N' := -2 * a ^ 2 * r * y + 2 * G * M * a ^ 2 * y) (hN.congr_deriv (by ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_y1, Matrix.of_apply]
  have h112 : HasDerivAt (fun η => gammaKerrY G M a r η 1 1 2) (dgammaKerrY G M a r y 2 1 1 2) y := by
    have hN := hid.const_mul (a ^ 2)
    have hq := kerr_y_quot_S1 (c := 1) hN hS one_ne_zero
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y1, Matrix.of_apply]; ring
  have h122 : HasDerivAt (fun η => gammaKerrY G M a r η 1 2 2) (dgammaKerrY G M a r y 2 1 2 2) y := by
    have hN := hasDerivAt_const y (-r * deltaKerr G M a r)
    have hq := kerr_y_quot_S1s hN hS hs
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_y1, Matrix.of_apply]; ring
  have h133 : HasDerivAt (fun η => gammaKerrY G M a r η 1 3 3) (dgammaKerrY G M a r y 2 1 3 3) y := by
    have hS2 : HasDerivAt (fun η => sigmaKerrY a r η ^ 2) (4 * a ^ 2 * y * sigmaKerrY a r y) y := by
      refine ((hS_d.fun_mul hS_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    have hKs := (hs_d.fun_mul hK).const_mul (G * M * a ^ 2)
    have hlin := (hS2.const_mul r).fun_sub hKs
    have hN := (hs_d.fun_mul hlin).const_mul (-deltaKerr G M a r)
    have hq := kerr_y_quot_S3
      (N' := -deltaKerr G M a r * (-2 * y * (r * sigmaKerrY a r y ^ 2 - G * M * a ^ 2 * s2Kerr y * (r ^ 2 - a ^ 2 * y ^ 2)) +
        s2Kerr y * (4 * a ^ 2 * r * y * sigmaKerrY a r y + 2 * G * M * a ^ 2 * y * (r ^ 2 - a ^ 2 * y ^ 2) +
          2 * G * M * a ^ 4 * y * s2Kerr y)))
      (hN.congr_deriv (by ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_1, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y1, Matrix.of_apply]; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    first
    | (refine (hasDerivAt_const y (0 : ℝ)).congr_deriv ?_; simp [dgammaKerrY, dgammaKerrY_y1])
    | exact h100
    | exact h103
    | exact h111
    | exact h112
    | exact h122
    | exact h133

private lemma gammaKerrY_hasDerivAt_y_lam2 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      HasDerivAt (fun η => gammaKerrY G M a r η 2 mu nu) (dgammaKerrY G M a r y 2 2 mu nu) y := by
  intro mu nu
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_d : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hs_d : HasDerivAt (fun η => s2Kerr η) (-2 * y) y := by
    have h := (hid.fun_pow 2).const_sub 1
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have h200 : HasDerivAt (fun η => gammaKerrY G M a r η 2 0 0) (dgammaKerrY G M a r y 2 2 0 0) y := by
    have hN := (hid.fun_mul hs_d).const_mul (2 * G * M * a ^ 2 * r)
    have hq := kerr_y_quot_S3 (N' := 2 * G * M * a ^ 2 * r * (1 - 3 * y ^ 2))
      (hN.congr_deriv (by simp only [s2Kerr]; ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y2, Matrix.of_apply]; ring
  have h203 : HasDerivAt (fun η => gammaKerrY G M a r η 2 0 3) (dgammaKerrY G M a r y 2 2 0 3) y := by
    have hN := (hid.fun_mul hs_d).const_mul (-2 * G * M * a * r * (r ^ 2 + a ^ 2))
    have hq := kerr_y_quot_S3 (N' := -2 * G * M * a * r * (r ^ 2 + a ^ 2) * (1 - 3 * y ^ 2))
      (hN.congr_deriv (by simp only [s2Kerr]; ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y2, Matrix.of_apply]; ring
  have h211 : HasDerivAt (fun η => gammaKerrY G M a r η 2 1 1) (dgammaKerrY G M a r y 2 2 1 1) y := by
    have hN := (hid.fun_mul hs_d).const_mul (-a ^ 2)
    have hq := kerr_y_quot_S1 (c := deltaKerr G M a r) (N' := -a ^ 2 * (1 - 3 * y ^ 2))
      (hN.congr_deriv (by simp only [s2Kerr]; ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y2, Matrix.of_apply]; ring
  have h212 : HasDerivAt (fun η => gammaKerrY G M a r η 2 1 2) (dgammaKerrY G M a r y 2 2 1 2) y := by
    have hq := kerr_y_quot_S1 (c := 1) (hasDerivAt_const y r) hS one_ne_zero
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y2, Matrix.of_apply]; ring
  have h222 : HasDerivAt (fun η => gammaKerrY G M a r η 2 2 2) (dgammaKerrY G M a r y 2 2 2 2) y := by
    have hN := hid.const_mul (r ^ 2 + a ^ 2)
    have hq := kerr_y_quot_S1s hN hS hs
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y2, Matrix.of_apply]; ring
  have h233 : HasDerivAt (fun η => gammaKerrY G M a r η 2 3 3) (dgammaKerrY G M a r y 2 2 3 3) y := by
    have hS2 : HasDerivAt (fun η => sigmaKerrY a r η ^ 2) (4 * a ^ 2 * y * sigmaKerrY a r y) y := by
      refine ((hS_d.fun_mul hS_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    have hlin := (hS2.const_mul (r ^ 2 + a ^ 2)).fun_add
      ((hs_d.fun_mul (hS_d.const_add (r ^ 2 + a ^ 2))).const_mul (2 * G * M * a ^ 2 * r))
    have hN := (hid.fun_mul hs_d).fun_mul hlin
    have hq := kerr_y_quot_S3
      (N' := (1 - 3 * y ^ 2) * ((r ^ 2 + a ^ 2) * sigmaKerrY a r y ^ 2 +
          2 * G * M * a ^ 2 * r * s2Kerr y * ((r ^ 2 + a ^ 2) + sigmaKerrY a r y)) +
        y * s2Kerr y * (4 * a ^ 2 * y * (r ^ 2 + a ^ 2) * sigmaKerrY a r y +
          2 * G * M * a ^ 2 * r * (-2 * y * ((r ^ 2 + a ^ 2) + sigmaKerrY a r y) +
            2 * a ^ 2 * y * s2Kerr y)))
      (hN.congr_deriv (by simp only [s2Kerr]; ring)) hS
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_2, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y2, Matrix.of_apply]; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    first
    | (refine (hasDerivAt_const y (0 : ℝ)).congr_deriv ?_; simp [dgammaKerrY, dgammaKerrY_y2])
    | exact h200
    | exact h203
    | exact h211
    | exact h212
    | exact h222
    | exact h233

private lemma gammaKerrY_hasDerivAt_y_lam3 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4,
      HasDerivAt (fun η => gammaKerrY G M a r η 3 mu nu) (dgammaKerrY G M a r y 2 3 mu nu) y := by
  intro mu nu
  have hid : HasDerivAt (fun η : ℝ => η) 1 y := hasDerivAt_id' y
  have hS_d : HasDerivAt (fun η => sigmaKerrY a r η) (2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hs_d : HasDerivAt (fun η => s2Kerr η) (-2 * y) y := by
    have h := (hid.fun_pow 2).const_sub 1
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hK : HasDerivAt (fun η => r ^ 2 - a ^ 2 * η ^ 2) (-2 * a ^ 2 * y) y := by
    have h := ((hid.fun_pow 2).const_mul (a ^ 2)).const_sub (r ^ 2)
    refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have h301 : HasDerivAt (fun η => gammaKerrY G M a r η 3 0 1) (dgammaKerrY G M a r y 2 3 0 1) y := by
    have hN := hK.const_mul (G * M * a)
    have hq := kerr_y_quot_S2 (c := deltaKerr G M a r) hN hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_3, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_y3, Matrix.of_apply]; ring
  have h302 : HasDerivAt (fun η => gammaKerrY G M a r η 3 0 2) (dgammaKerrY G M a r y 2 3 0 2) y := by
    have hN := hid.const_mul (2 * G * M * a * r)
    have hq := kerr_y_quot_S2s hN hS hs
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_3, Matrix.of_apply]
    · simp only [dgammaKerrY, dgammaKerrY_y3, Matrix.of_apply]; ring
  have h313 : HasDerivAt (fun η => gammaKerrY G M a r η 3 1 3) (dgammaKerrY G M a r y 2 3 1 3) y := by
    have hS2g := (hS_d.fun_mul (hS_d.sub_const (2 * G * M * r))).const_mul r
    have hN := hS2g.fun_sub ((hs_d.fun_mul hK).const_mul (G * M * a ^ 2))
    have hq := kerr_y_quot_S2 (c := deltaKerr G M a r)
      (N' := r * (2 * a ^ 2 * y * (sigmaKerrY a r y - 2 * G * M * r) +
        sigmaKerrY a r y * (2 * a ^ 2 * y)) -
        G * M * a ^ 2 * (-2 * y * (r ^ 2 - a ^ 2 * y ^ 2) - 2 * a ^ 2 * y * s2Kerr y))
      (hN.congr_deriv (by ring)) hS hDe
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_3, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y3, Matrix.of_apply]; ring
  have h323 : HasDerivAt (fun η => gammaKerrY G M a r η 3 2 3) (dgammaKerrY G M a r y 2 3 2 3) y := by
    have hS2 : HasDerivAt (fun η => sigmaKerrY a r η ^ 2) (4 * a ^ 2 * y * sigmaKerrY a r y) y := by
      refine ((hS_d.fun_mul hS_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by ring)).congr_deriv (by ring)
    have hlin := hS2.fun_add (hs_d.const_mul (2 * G * M * a ^ 2 * r))
    have hN := (hid.fun_mul hlin).fun_neg
    have hq := kerr_y_quot_S2s
      (N' := -(sigmaKerrY a r y ^ 2 + 2 * G * M * a ^ 2 * r * s2Kerr y) -
        y * (4 * a ^ 2 * y * sigmaKerrY a r y - 4 * G * M * a ^ 2 * r * y))
      (hN.congr_deriv (by ring)) hS hs
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_)).congr_deriv ?_
    · simp only [gammaKerrY, gammaKerrY_3, Matrix.of_apply]; ring
    · simp only [dgammaKerrY, dgammaKerrY_y3, Matrix.of_apply]; ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
    first
    | (refine (hasDerivAt_const y (0 : ℝ)).congr_deriv ?_; simp [dgammaKerrY, dgammaKerrY_y3])
    | exact h301
    | exact h302
    | exact h313
    | exact h323

private lemma gammaKerrY_hasDerivAt_all (G M a r y t φ : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    (∀ lam mu nu : Fin 4,
      HasDerivAt (fun _ => gammaKerrY G M a r y lam mu nu) (dgammaKerrY G M a r y 0 lam mu nu) t) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt (fun ρ => gammaKerrY G M a ρ y lam mu nu) (dgammaKerrY G M a r y 1 lam mu nu) r) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt (fun η => gammaKerrY G M a r η lam mu nu) (dgammaKerrY G M a r y 2 lam mu nu) y) ∧
    (∀ lam mu nu : Fin 4,
      HasDerivAt (fun _ => gammaKerrY G M a r y lam mu nu) (dgammaKerrY G M a r y 3 lam mu nu) φ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam mu nu; simp [dgammaKerrY]; exact hasDerivAt_const t _
  · intro lam mu nu
    rcases fin4_cases lam with rfl | rfl | rfl | rfl
    · exact gammaKerrY_hasDerivAt_r_lam0 G M a r y hS hDe mu nu
    · exact gammaKerrY_hasDerivAt_r_lam1 G M a r y hS hDe hs mu nu
    · exact gammaKerrY_hasDerivAt_r_lam2 G M a r y hS hDe hs mu nu
    · exact gammaKerrY_hasDerivAt_r_lam3 G M a r y hS hDe hs mu nu
  · intro lam mu nu
    rcases fin4_cases lam with rfl | rfl | rfl | rfl
    · exact gammaKerrY_hasDerivAt_y_lam0 G M a r y hS hDe mu nu
    · exact gammaKerrY_hasDerivAt_y_lam1 G M a r y hS hDe hs mu nu
    · exact gammaKerrY_hasDerivAt_y_lam2 G M a r y hS hDe hs mu nu
    · exact gammaKerrY_hasDerivAt_y_lam3 G M a r y hS hDe hs mu nu
  · intro lam mu nu; simp [dgammaKerrY]; exact hasDerivAt_const φ _

-- Contracted Christoffel trace identities and derivative symmetry for Kerr:
private lemma gammaKerrY_symm (G M a r y : ℝ) (l m n : Fin 4) :
    gammaKerrY G M a r y l m n = gammaKerrY G M a r y l n m := by
  fin_cases l <;> fin_cases m <;> fin_cases n <;> rfl

private lemma dgammaKerrY_symm (G M a r y : ℝ) (dir l m n : Fin 4) :
    dgammaKerrY G M a r y dir l m n = dgammaKerrY G M a r y dir l n m := by
  rcases fin4_cases dir with rfl | rfl | rfl | rfl
  · rfl
  · rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases n with rfl | rfl | rfl | rfl <;>
      rfl
  · rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases n with rfl | rfl | rfl | rfl <;>
      rfl
  · rfl

private lemma gammaKerrY_trace (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    (∑ l : Fin 4, gammaKerrY G M a r y l 0 l = 0) ∧
    (∑ l : Fin 4, gammaKerrY G M a r y l 1 l = 2 * r / sigmaKerrY a r y) ∧
    (∑ l : Fin 4, gammaKerrY G M a r y l 2 l = 2 * a ^ 2 * y / sigmaKerrY a r y) ∧
    (∑ l : Fin 4, gammaKerrY G M a r y l 3 l = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3]
  · simp only [Fin.sum_univ_four, gammaKerrY, gammaKerrY_0, gammaKerrY_1,
      gammaKerrY_2, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hDe]; simp only [sigmaKerrY, deltaKerr, s2Kerr]; ring
  · simp only [Fin.sum_univ_four, gammaKerrY, gammaKerrY_0, gammaKerrY_1,
      gammaKerrY_2, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  · simp [Fin.sum_univ_four, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3]

private lemma dgammaKerrY_trace_r (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    (∑ l : Fin 4, dgammaKerrY G M a r y 1 l 0 l = 0) ∧
    (∑ l : Fin 4, dgammaKerrY G M a r y 1 l 1 l = (2 * sigmaKerrY a r y - 4 * r ^ 2) / sigmaKerrY a r y ^ 2) ∧
    (∑ l : Fin 4, dgammaKerrY G M a r y 1 l 2 l = -4 * a ^ 2 * r * y / sigmaKerrY a r y ^ 2) ∧
    (∑ l : Fin 4, dgammaKerrY G M a r y 1 l 3 l = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r0, dgammaKerrY_r1, dgammaKerrY_r2, dgammaKerrY_r3]
  · simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r0, dgammaKerrY_r1,
      dgammaKerrY_r2, dgammaKerrY_r3, Matrix.of_apply]
    field_simp [hS, hDe, hs]; simp only [sigmaKerrY, deltaKerr, s2Kerr]; ring
  · simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r0, dgammaKerrY_r1,
      dgammaKerrY_r2, dgammaKerrY_r3, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  · simp [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r0, dgammaKerrY_r1, dgammaKerrY_r2, dgammaKerrY_r3]

private lemma dgammaKerrY_trace_y (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    (∑ l : Fin 4, dgammaKerrY G M a r y 2 l 0 l = 0) ∧
    (∑ l : Fin 4, dgammaKerrY G M a r y 2 l 1 l = -4 * a ^ 2 * r * y / sigmaKerrY a r y ^ 2) ∧
    (∑ l : Fin 4, dgammaKerrY G M a r y 2 l 2 l =
      (2 * a ^ 2 * sigmaKerrY a r y - 4 * a ^ 4 * y ^ 2) / sigmaKerrY a r y ^ 2) ∧
    (∑ l : Fin 4, dgammaKerrY G M a r y 2 l 3 l = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_y0, dgammaKerrY_y1, dgammaKerrY_y2, dgammaKerrY_y3]
  · simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_y0, dgammaKerrY_y1,
      dgammaKerrY_y2, dgammaKerrY_y3, Matrix.of_apply]
    field_simp [hS, hDe, hs]; simp only [sigmaKerrY, deltaKerr, s2Kerr]; ring
  · simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_y0, dgammaKerrY_y1,
      dgammaKerrY_y2, dgammaKerrY_y3, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  · simp [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_y0, dgammaKerrY_y1, dgammaKerrY_y2, dgammaKerrY_y3]

private lemma gammaKerrY_trace_1_symm (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    (∑ l : Fin 4, gammaKerrY G M a r y l l 1) = 2 * r / sigmaKerrY a r y := by
  have h : (∑ l : Fin 4, gammaKerrY G M a r y l l 1) =
      ∑ l : Fin 4, gammaKerrY G M a r y l 1 l :=
    Finset.sum_congr rfl fun l _ => gammaKerrY_symm G M a r y l l 1
  rw [h]
  exact (gammaKerrY_trace G M a r y hS hDe hs).2.1

private lemma gammaKerrY_trace_2_symm (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    (∑ l : Fin 4, gammaKerrY G M a r y l l 2) = 2 * a ^ 2 * y / sigmaKerrY a r y := by
  have h : (∑ l : Fin 4, gammaKerrY G M a r y l l 2) =
      ∑ l : Fin 4, gammaKerrY G M a r y l 2 l :=
    Finset.sum_congr rfl fun l _ => gammaKerrY_symm G M a r y l l 2
  rw [h]
  exact (gammaKerrY_trace G M a r y hS hDe hs).2.2.1

private lemma ricciKerrY_00 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 0 0 = 0 := by
  have htr1 := gammaKerrY_trace_1_symm G M a r y hS hDe hs
  have htr2 := gammaKerrY_trace_2_symm G M a r y hS hDe hs
  have hp1 : dgammaKerrY G M a r y 1 1 0 0 +
      (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 0 0 =
      (-2 * G * M * a ^ 2 * r ^ 3 + 6 * G * M * a ^ 2 * r ^ 3 * y ^ 2 +
        6 * G * M * a ^ 4 * r * y ^ 2 - 2 * G * M * a ^ 4 * r * y ^ 4 +
        2 * G ^ 2 * M ^ 2 * r ^ 4 - 12 * G ^ 2 * M ^ 2 * a ^ 2 * r ^ 2 * y ^ 2 +
        2 * G ^ 2 * M ^ 2 * a ^ 4 * y ^ 4) / sigmaKerrY a r y ^ 4 := by
    simp only [dgammaKerrY, dgammaKerrY_r1, gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    field_simp [hS]; simp only [sigmaKerrY, deltaKerr]; ring
  have hp2 : dgammaKerrY G M a r y 2 2 0 0 +
      (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 0 0 =
      (2 * G * M * a ^ 2 * r ^ 3 - 6 * G * M * a ^ 2 * r ^ 3 * y ^ 2 -
        6 * G * M * a ^ 4 * r * y ^ 2 + 2 * G * M * a ^ 4 * r * y ^ 4) / sigmaKerrY a r y ^ 4 := by
    simp only [dgammaKerrY, dgammaKerrY_y2, gammaKerrY, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_1 : gammaKerrY G M a r y 0 0 1 * gammaKerrY G M a r y 1 0 0 +
      gammaKerrY G M a r y 3 0 1 * gammaKerrY G M a r y 1 0 3 =
      G ^ 2 * M ^ 2 * (r ^ 2 - a ^ 2 * y ^ 2) ^ 2 / sigmaKerrY a r y ^ 4 := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hDe]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_2 : gammaKerrY G M a r y 0 0 2 * gammaKerrY G M a r y 2 0 0 +
      gammaKerrY G M a r y 3 0 2 * gammaKerrY G M a r y 2 0 3 =
      -(4 * G ^ 2 * M ^ 2 * a ^ 2 * r ^ 2 * y ^ 2) / sigmaKerrY a r y ^ 4 := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_2, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  have hsplit_raw : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 0 0 =
      (dgammaKerrY G M a r y 1 1 0 0 +
        (∑ l : Fin 4, gammaKerrY G M a r y l l 1) * gammaKerrY G M a r y 1 0 0) +
      (dgammaKerrY G M a r y 2 2 0 0 +
        (∑ l : Fin 4, gammaKerrY G M a r y l l 2) * gammaKerrY G M a r y 2 0 0) -
      2 * (gammaKerrY G M a r y 0 0 1 * gammaKerrY G M a r y 1 0 0 +
        gammaKerrY G M a r y 3 0 1 * gammaKerrY G M a r y 1 0 3 +
        (gammaKerrY G M a r y 0 0 2 * gammaKerrY G M a r y 2 0 0 +
          gammaKerrY G M a r y 3 0 2 * gammaKerrY G M a r y 2 0 3)) := by
    unfold ricci4
    simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y2,
      gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      Matrix.zero_apply, Matrix.of_apply]
    ring
  have hsplit : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 0 0 =
      (dgammaKerrY G M a r y 1 1 0 0 + (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 0 0) +
      (dgammaKerrY G M a r y 2 2 0 0 + (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 0 0) -
      2 * (gammaKerrY G M a r y 0 0 1 * gammaKerrY G M a r y 1 0 0 +
        gammaKerrY G M a r y 3 0 1 * gammaKerrY G M a r y 1 0 3 +
        (gammaKerrY G M a r y 0 0 2 * gammaKerrY G M a r y 2 0 0 +
          gammaKerrY G M a r y 3 0 2 * gammaKerrY G M a r y 2 0 3)) := by
    rw [hsplit_raw, htr1, htr2]
  rw [hsplit, hp1, hp2, hp4_1, hp4_2]
  ring

private lemma ricciKerrY_03 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 0 3 = 0 := by
  have hp1 : dgammaKerrY G M a r y 1 1 0 3 +
      (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 0 3 =
      (2 * G * M * a ^ 3 * r ^ 3 - 8 * G * M * a ^ 3 * r ^ 3 * y ^ 2 +
        6 * G * M * a ^ 3 * r ^ 3 * y ^ 4 - 6 * G * M * a ^ 5 * r * y ^ 2 +
        8 * G * M * a ^ 5 * r * y ^ 4 - 2 * G * M * a ^ 5 * r * y ^ 6 -
        2 * G ^ 2 * M ^ 2 * a * r ^ 4 + 2 * G ^ 2 * M ^ 2 * a * r ^ 4 * y ^ 2 +
        12 * G ^ 2 * M ^ 2 * a ^ 3 * r ^ 2 * y ^ 2 - 12 * G ^ 2 * M ^ 2 * a ^ 3 * r ^ 2 * y ^ 4 -
        2 * G ^ 2 * M ^ 2 * a ^ 5 * y ^ 4 + 2 * G ^ 2 * M ^ 2 * a ^ 5 * y ^ 6) /
        sigmaKerrY a r y ^ 4 := by
    simp only [dgammaKerrY, dgammaKerrY_r1, gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    field_simp [hS]; simp only [sigmaKerrY, deltaKerr, s2Kerr]; ring
  have hp2 : dgammaKerrY G M a r y 2 2 0 3 +
      (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 0 3 =
      (-2 * G * M * a * r ^ 5 + 6 * G * M * a * r ^ 5 * y ^ 2 -
        2 * G * M * a ^ 3 * r ^ 3 + 12 * G * M * a ^ 3 * r ^ 3 * y ^ 2 -
        2 * G * M * a ^ 3 * r ^ 3 * y ^ 4 + 6 * G * M * a ^ 5 * r * y ^ 2 -
        2 * G * M * a ^ 5 * r * y ^ 4) / sigmaKerrY a r y ^ 4 := by
    simp only [dgammaKerrY, dgammaKerrY_y2, gammaKerrY, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_1 : gammaKerrY G M a r y 0 3 1 * gammaKerrY G M a r y 1 0 0 +
      gammaKerrY G M a r y 3 3 1 * gammaKerrY G M a r y 1 0 3 +
      gammaKerrY G M a r y 1 3 0 * gammaKerrY G M a r y 0 0 1 +
      gammaKerrY G M a r y 1 3 3 * gammaKerrY G M a r y 3 0 1 =
      (-2 * G * M * a * r ^ 5 + 2 * G * M * a * r ^ 5 * y ^ 2 +
        2 * G * M * a ^ 5 * r * y ^ 4 - 2 * G * M * a ^ 5 * r * y ^ 6 -
        2 * G ^ 2 * M ^ 2 * a * r ^ 4 + 2 * G ^ 2 * M ^ 2 * a * r ^ 4 * y ^ 2 +
        4 * G ^ 2 * M ^ 2 * a ^ 3 * r ^ 2 * y ^ 2 - 4 * G ^ 2 * M ^ 2 * a ^ 3 * r ^ 2 * y ^ 4 -
        2 * G ^ 2 * M ^ 2 * a ^ 5 * y ^ 4 + 2 * G ^ 2 * M ^ 2 * a ^ 5 * y ^ 6) /
        sigmaKerrY a r y ^ 4 := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hDe]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_2 : gammaKerrY G M a r y 0 3 2 * gammaKerrY G M a r y 2 0 0 +
      gammaKerrY G M a r y 3 3 2 * gammaKerrY G M a r y 2 0 3 +
      gammaKerrY G M a r y 2 3 0 * gammaKerrY G M a r y 0 0 2 +
      gammaKerrY G M a r y 2 3 3 * gammaKerrY G M a r y 3 0 2 =
      (4 * G * M * a * r ^ 5 * y ^ 2 + 4 * G * M * a ^ 3 * r ^ 3 * y ^ 2 +
        4 * G * M * a ^ 3 * r ^ 3 * y ^ 4 + 4 * G * M * a ^ 5 * r * y ^ 4 +
        8 * G ^ 2 * M ^ 2 * a ^ 3 * r ^ 2 * y ^ 2 - 8 * G ^ 2 * M ^ 2 * a ^ 3 * r ^ 2 * y ^ 4) /
        sigmaKerrY a r y ^ 4 := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_2, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  have hsplit : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 0 3 =
      (dgammaKerrY G M a r y 1 1 0 3 + (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 0 3) +
      (dgammaKerrY G M a r y 2 2 0 3 + (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 0 3) -
      ((gammaKerrY G M a r y 0 3 1 * gammaKerrY G M a r y 1 0 0 +
        gammaKerrY G M a r y 3 3 1 * gammaKerrY G M a r y 1 0 3 +
        gammaKerrY G M a r y 1 3 0 * gammaKerrY G M a r y 0 0 1 +
        gammaKerrY G M a r y 1 3 3 * gammaKerrY G M a r y 3 0 1) +
       (gammaKerrY G M a r y 0 3 2 * gammaKerrY G M a r y 2 0 0 +
        gammaKerrY G M a r y 3 3 2 * gammaKerrY G M a r y 2 0 3 +
        gammaKerrY G M a r y 2 3 0 * gammaKerrY G M a r y 0 0 2 +
        gammaKerrY G M a r y 2 3 3 * gammaKerrY G M a r y 3 0 2)) := by
    have htr1 := gammaKerrY_trace_1_symm G M a r y hS hDe hs
    have htr2 := gammaKerrY_trace_2_symm G M a r y hS hDe hs
    have hsplit_raw : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 0 3 =
        (dgammaKerrY G M a r y 1 1 0 3 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 1) * gammaKerrY G M a r y 1 0 3) +
        (dgammaKerrY G M a r y 2 2 0 3 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 2) * gammaKerrY G M a r y 2 0 3) -
        ((gammaKerrY G M a r y 0 3 1 * gammaKerrY G M a r y 1 0 0 +
          gammaKerrY G M a r y 3 3 1 * gammaKerrY G M a r y 1 0 3 +
          gammaKerrY G M a r y 1 3 0 * gammaKerrY G M a r y 0 0 1 +
          gammaKerrY G M a r y 1 3 3 * gammaKerrY G M a r y 3 0 1) +
         (gammaKerrY G M a r y 0 3 2 * gammaKerrY G M a r y 2 0 0 +
          gammaKerrY G M a r y 3 3 2 * gammaKerrY G M a r y 2 0 3 +
          gammaKerrY G M a r y 2 3 0 * gammaKerrY G M a r y 0 0 2 +
          gammaKerrY G M a r y 2 3 3 * gammaKerrY G M a r y 3 0 2)) := by
      unfold ricci4
      simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y2,
        gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
        Matrix.zero_apply, Matrix.of_apply]
      ring
    rw [hsplit_raw, htr1, htr2]
  rw [hsplit, hp1, hp2, hp4_1, hp4_2]
  ring

private lemma ricciKerrY_11 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 1 1 = 0 := by
  have htr_d := (dgammaKerrY_trace_r G M a r y hS hDe hs).2.1
  have hp1 : dgammaKerrY G M a r y 1 1 1 1 +
      (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 1 1 =
      (-a ^ 2 * r ^ 2 + a ^ 2 * r ^ 2 * y ^ 2 + a ^ 4 - a ^ 4 * y ^ 2 -
        2 * G * M * a ^ 2 * r - 2 * G * M * a ^ 2 * r * y ^ 2 +
        2 * G ^ 2 * M ^ 2 * r ^ 2 + 2 * G ^ 2 * M ^ 2 * a ^ 2 * y ^ 2) /
        (sigmaKerrY a r y * deltaKerr G M a r ^ 2) := by
    simp only [dgammaKerrY, dgammaKerrY_r1, gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    field_simp [hS, hDe]; simp only [sigmaKerrY, deltaKerr, s2Kerr]; ring
  have hp2 : dgammaKerrY G M a r y 2 2 1 1 +
      (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 1 1 =
      (-a ^ 2 + 3 * a ^ 2 * y ^ 2) / (sigmaKerrY a r y * deltaKerr G M a r) := by
    simp only [dgammaKerrY, dgammaKerrY_y2, gammaKerrY, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS, hDe]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_03 : gammaKerrY G M a r y 0 1 0 ^ 2 +
      2 * gammaKerrY G M a r y 0 1 3 * gammaKerrY G M a r y 3 1 0 +
      gammaKerrY G M a r y 3 1 3 ^ 2 =
      (r ^ 6 + 2 * a ^ 2 * r ^ 4 * y ^ 2 + a ^ 4 * r ^ 2 * y ^ 4 -
        4 * G * M * r ^ 5 - 2 * G * M * a ^ 2 * r ^ 3 - 2 * G * M * a ^ 2 * r ^ 3 * y ^ 2 +
        2 * G * M * a ^ 4 * r * y ^ 2 - 2 * G * M * a ^ 4 * r * y ^ 4 +
        5 * G ^ 2 * M ^ 2 * r ^ 4 - 2 * G ^ 2 * M ^ 2 * a ^ 2 * r ^ 2 * y ^ 2 +
        G ^ 2 * M ^ 2 * a ^ 4 * y ^ 4) / (sigmaKerrY a r y ^ 2 * deltaKerr G M a r ^ 2) := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hDe]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_12 : gammaKerrY G M a r y 1 1 1 ^ 2 +
      2 * gammaKerrY G M a r y 1 1 2 * gammaKerrY G M a r y 2 1 1 +
      gammaKerrY G M a r y 2 1 2 ^ 2 =
      (r ^ 6 + 2 * a ^ 2 * r ^ 4 + 2 * a ^ 4 * r ^ 2 - 4 * a ^ 4 * r ^ 2 * y ^ 2 +
        3 * a ^ 4 * r ^ 2 * y ^ 4 - 2 * a ^ 6 * y ^ 2 + 2 * a ^ 6 * y ^ 4 -
        4 * G * M * r ^ 5 - 6 * G * M * a ^ 2 * r ^ 3 + 2 * G * M * a ^ 2 * r ^ 3 * y ^ 2 +
        6 * G * M * a ^ 4 * r * y ^ 2 - 6 * G * M * a ^ 4 * r * y ^ 4 +
        5 * G ^ 2 * M ^ 2 * r ^ 4 - 2 * G ^ 2 * M ^ 2 * a ^ 2 * r ^ 2 * y ^ 2 +
        G ^ 2 * M ^ 2 * a ^ 4 * y ^ 4) / (sigmaKerrY a r y ^ 2 * deltaKerr G M a r ^ 2) := by
    simp only [gammaKerrY, gammaKerrY_1, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS, hDe]; simp only [deltaKerr, s2Kerr]; ring
  have hsplit : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 1 1 =
      (dgammaKerrY G M a r y 1 1 1 1 + (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 1 1) +
      (dgammaKerrY G M a r y 2 2 1 1 + (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 1 1) -
      (∑ l : Fin 4, dgammaKerrY G M a r y 1 l 1 l) -
      (gammaKerrY G M a r y 0 1 0 ^ 2 +
        2 * gammaKerrY G M a r y 0 1 3 * gammaKerrY G M a r y 3 1 0 +
        gammaKerrY G M a r y 3 1 3 ^ 2 +
        (gammaKerrY G M a r y 1 1 1 ^ 2 +
          2 * gammaKerrY G M a r y 1 1 2 * gammaKerrY G M a r y 2 1 1 +
          gammaKerrY G M a r y 2 1 2 ^ 2)) := by
    have htr1 := gammaKerrY_trace_1_symm G M a r y hS hDe hs
    have htr2 := gammaKerrY_trace_2_symm G M a r y hS hDe hs
    have hsplit_raw : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 1 1 =
        (dgammaKerrY G M a r y 1 1 1 1 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 1) * gammaKerrY G M a r y 1 1 1) +
        (dgammaKerrY G M a r y 2 2 1 1 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 2) * gammaKerrY G M a r y 2 1 1) -
        (∑ l : Fin 4, dgammaKerrY G M a r y 1 l 1 l) -
        (gammaKerrY G M a r y 0 1 0 ^ 2 +
          2 * gammaKerrY G M a r y 0 1 3 * gammaKerrY G M a r y 3 1 0 +
          gammaKerrY G M a r y 3 1 3 ^ 2 +
          (gammaKerrY G M a r y 1 1 1 ^ 2 +
            2 * gammaKerrY G M a r y 1 1 2 * gammaKerrY G M a r y 2 1 1 +
            gammaKerrY G M a r y 2 1 2 ^ 2)) := by
      unfold ricci4
      simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r0, dgammaKerrY_r1,
        dgammaKerrY_r2, dgammaKerrY_r3, dgammaKerrY_y2,
        gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
        Matrix.zero_apply, Matrix.of_apply]
      ring
    rw [hsplit_raw, htr1, htr2]
  rw [hsplit, hp1, hp2, htr_d, hp4_03, hp4_12]
  field_simp [hS, hDe]; simp only [sigmaKerrY, deltaKerr]; ring

private lemma ricciKerrY_12 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 1 2 = 0 := by
  have htr_d := (dgammaKerrY_trace_y G M a r y hS hDe hs).2.1
  have hp1 : dgammaKerrY G M a r y 1 1 1 2 +
      (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 1 2 = 0 := by
    simp only [dgammaKerrY, dgammaKerrY_r1, gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    field_simp [hS]; ring
  have hp2 : dgammaKerrY G M a r y 2 2 1 2 +
      (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 1 2 = 0 := by
    simp only [dgammaKerrY, dgammaKerrY_y2, gammaKerrY, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS]; ring
  have hp4_03 : gammaKerrY G M a r y 0 2 0 * gammaKerrY G M a r y 0 1 0 +
      gammaKerrY G M a r y 0 2 3 * gammaKerrY G M a r y 3 1 0 +
      gammaKerrY G M a r y 3 2 0 * gammaKerrY G M a r y 0 1 3 +
      gammaKerrY G M a r y 3 2 3 * gammaKerrY G M a r y 3 1 3 =
      (-r ^ 3 * y - a ^ 2 * r * y ^ 3 + 2 * G * M * r ^ 2 * y -
        G * M * a ^ 2 * y + G * M * a ^ 2 * y ^ 3) /
        (sigmaKerrY a r y * deltaKerr G M a r * s2Kerr y) := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hDe, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_12 : gammaKerrY G M a r y 1 2 1 * gammaKerrY G M a r y 1 1 1 +
      gammaKerrY G M a r y 1 2 2 * gammaKerrY G M a r y 2 1 1 +
      gammaKerrY G M a r y 2 2 1 * gammaKerrY G M a r y 1 1 2 +
      gammaKerrY G M a r y 2 2 2 * gammaKerrY G M a r y 2 1 2 =
      (r ^ 5 * y + 4 * a ^ 2 * r ^ 3 * y - 2 * a ^ 2 * r ^ 3 * y ^ 3 +
        4 * a ^ 4 * r * y - 4 * a ^ 4 * r * y ^ 3 + a ^ 4 * r * y ^ 5 -
        2 * G * M * r ^ 4 * y - 7 * G * M * a ^ 2 * r ^ 2 * y +
        5 * G * M * a ^ 2 * r ^ 2 * y ^ 3 + G * M * a ^ 4 * y ^ 3 - G * M * a ^ 4 * y ^ 5) /
        (sigmaKerrY a r y ^ 2 * deltaKerr G M a r * s2Kerr y) := by
    simp only [gammaKerrY, gammaKerrY_1, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS, hDe, hs]; simp only [deltaKerr, s2Kerr]; ring
  have hsplit : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 1 2 =
      (dgammaKerrY G M a r y 1 1 1 2 + (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 1 2) +
      (dgammaKerrY G M a r y 2 2 1 2 + (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 1 2) -
      (∑ l : Fin 4, dgammaKerrY G M a r y 2 l 1 l) -
      ((gammaKerrY G M a r y 0 2 0 * gammaKerrY G M a r y 0 1 0 +
        gammaKerrY G M a r y 0 2 3 * gammaKerrY G M a r y 3 1 0 +
        gammaKerrY G M a r y 3 2 0 * gammaKerrY G M a r y 0 1 3 +
        gammaKerrY G M a r y 3 2 3 * gammaKerrY G M a r y 3 1 3) +
       (gammaKerrY G M a r y 1 2 1 * gammaKerrY G M a r y 1 1 1 +
        gammaKerrY G M a r y 1 2 2 * gammaKerrY G M a r y 2 1 1 +
        gammaKerrY G M a r y 2 2 1 * gammaKerrY G M a r y 1 1 2 +
        gammaKerrY G M a r y 2 2 2 * gammaKerrY G M a r y 2 1 2)) := by
    have htr1 := gammaKerrY_trace_1_symm G M a r y hS hDe hs
    have htr2 := gammaKerrY_trace_2_symm G M a r y hS hDe hs
    have hsplit_raw : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 1 2 =
        (dgammaKerrY G M a r y 1 1 1 2 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 1) * gammaKerrY G M a r y 1 1 2) +
        (dgammaKerrY G M a r y 2 2 1 2 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 2) * gammaKerrY G M a r y 2 1 2) -
        (∑ l : Fin 4, dgammaKerrY G M a r y 2 l 1 l) -
        ((gammaKerrY G M a r y 0 2 0 * gammaKerrY G M a r y 0 1 0 +
          gammaKerrY G M a r y 0 2 3 * gammaKerrY G M a r y 3 1 0 +
          gammaKerrY G M a r y 3 2 0 * gammaKerrY G M a r y 0 1 3 +
          gammaKerrY G M a r y 3 2 3 * gammaKerrY G M a r y 3 1 3) +
         (gammaKerrY G M a r y 1 2 1 * gammaKerrY G M a r y 1 1 1 +
          gammaKerrY G M a r y 1 2 2 * gammaKerrY G M a r y 2 1 1 +
          gammaKerrY G M a r y 2 2 1 * gammaKerrY G M a r y 1 1 2 +
          gammaKerrY G M a r y 2 2 2 * gammaKerrY G M a r y 2 1 2)) := by
      unfold ricci4
      simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y0,
        dgammaKerrY_y1, dgammaKerrY_y2, dgammaKerrY_y3,
        gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
        Matrix.zero_apply, Matrix.of_apply]
      ring
    rw [hsplit_raw, htr1, htr2]
  rw [hsplit, hp1, hp2, htr_d, hp4_03, hp4_12]
  field_simp [hS, hDe, hs]; simp only [sigmaKerrY, deltaKerr, s2Kerr]; ring

private lemma ricciKerrY_22 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 2 2 = 0 := by
  have htr_d := (dgammaKerrY_trace_y G M a r y hS hDe hs).2.2.1
  have hp1 : dgammaKerrY G M a r y 1 1 2 2 +
      (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 2 2 =
      (-3 * r ^ 2 - a ^ 2 + 4 * G * M * r) / (sigmaKerrY a r y * s2Kerr y) := by
    simp only [dgammaKerrY, dgammaKerrY_r1, gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, deltaKerr]; ring
  have hp2 : dgammaKerrY G M a r y 2 2 2 2 +
      (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 2 2 =
      (r ^ 2 + r ^ 2 * y ^ 2 + a ^ 2 + a ^ 2 * y ^ 2) / (sigmaKerrY a r y * s2Kerr y ^ 2) := by
    simp only [dgammaKerrY, dgammaKerrY_y2, gammaKerrY, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_03 : gammaKerrY G M a r y 0 2 0 ^ 2 +
      2 * gammaKerrY G M a r y 0 2 3 * gammaKerrY G M a r y 3 2 0 +
      gammaKerrY G M a r y 3 2 3 ^ 2 =
      (r ^ 4 * y ^ 2 + 2 * a ^ 2 * r ^ 2 * y ^ 4 + a ^ 4 * y ^ 6 +
        4 * G * M * a ^ 2 * r * y ^ 2 - 4 * G * M * a ^ 2 * r * y ^ 4) /
        (sigmaKerrY a r y ^ 2 * s2Kerr y ^ 2) := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_12 : gammaKerrY G M a r y 1 2 1 ^ 2 +
      2 * gammaKerrY G M a r y 1 2 2 * gammaKerrY G M a r y 2 2 1 +
      gammaKerrY G M a r y 2 2 2 ^ 2 =
      (-2 * r ^ 4 + 3 * r ^ 4 * y ^ 2 - 2 * a ^ 2 * r ^ 2 + 4 * a ^ 2 * r ^ 2 * y ^ 2 +
        2 * a ^ 4 * y ^ 2 - 2 * a ^ 4 * y ^ 4 + a ^ 4 * y ^ 6 +
        4 * G * M * r ^ 3 - 4 * G * M * r ^ 3 * y ^ 2) / (sigmaKerrY a r y ^ 2 * s2Kerr y ^ 2) := by
    simp only [gammaKerrY, gammaKerrY_1, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS, hs]; simp only [deltaKerr, s2Kerr]; ring
  have hsplit : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 2 2 =
      (dgammaKerrY G M a r y 1 1 2 2 + (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 2 2) +
      (dgammaKerrY G M a r y 2 2 2 2 + (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 2 2) -
      (∑ l : Fin 4, dgammaKerrY G M a r y 2 l 2 l) -
      (gammaKerrY G M a r y 0 2 0 ^ 2 +
        2 * gammaKerrY G M a r y 0 2 3 * gammaKerrY G M a r y 3 2 0 +
        gammaKerrY G M a r y 3 2 3 ^ 2 +
        (gammaKerrY G M a r y 1 2 1 ^ 2 +
          2 * gammaKerrY G M a r y 1 2 2 * gammaKerrY G M a r y 2 2 1 +
          gammaKerrY G M a r y 2 2 2 ^ 2)) := by
    have htr1 := gammaKerrY_trace_1_symm G M a r y hS hDe hs
    have htr2 := gammaKerrY_trace_2_symm G M a r y hS hDe hs
    have hsplit_raw : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 2 2 =
        (dgammaKerrY G M a r y 1 1 2 2 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 1) * gammaKerrY G M a r y 1 2 2) +
        (dgammaKerrY G M a r y 2 2 2 2 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 2) * gammaKerrY G M a r y 2 2 2) -
        (∑ l : Fin 4, dgammaKerrY G M a r y 2 l 2 l) -
        (gammaKerrY G M a r y 0 2 0 ^ 2 +
          2 * gammaKerrY G M a r y 0 2 3 * gammaKerrY G M a r y 3 2 0 +
          gammaKerrY G M a r y 3 2 3 ^ 2 +
          (gammaKerrY G M a r y 1 2 1 ^ 2 +
            2 * gammaKerrY G M a r y 1 2 2 * gammaKerrY G M a r y 2 2 1 +
            gammaKerrY G M a r y 2 2 2 ^ 2)) := by
      unfold ricci4
      simp only [Fin.sum_univ_four, dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y0,
        dgammaKerrY_y1, dgammaKerrY_y2, dgammaKerrY_y3,
        gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
        Matrix.zero_apply, Matrix.of_apply]
      ring
    rw [hsplit_raw, htr1, htr2]
  rw [hsplit, hp1, hp2, htr_d, hp4_03, hp4_12]
  field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring

private lemma ricciKerrY_33 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 3 3 = 0 := by
  have hp1 : dgammaKerrY G M a r y 1 1 3 3 +
      (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 3 3 =
      (-3 * r ^ 8 + 3 * r ^ 8 * y ^ 2 - a ^ 2 * r ^ 6 - 8 * a ^ 2 * r ^ 6 * y ^ 2 +
        9 * a ^ 2 * r ^ 6 * y ^ 4 - 3 * a ^ 4 * r ^ 4 * y ^ 2 - 6 * a ^ 4 * r ^ 4 * y ^ 4 +
        9 * a ^ 4 * r ^ 4 * y ^ 6 - 3 * a ^ 6 * r ^ 2 * y ^ 4 + 3 * a ^ 6 * r ^ 2 * y ^ 8 -
        a ^ 8 * y ^ 6 + a ^ 8 * y ^ 8 + 4 * G * M * r ^ 7 - 4 * G * M * r ^ 7 * y ^ 2 +
        12 * G * M * a ^ 2 * r ^ 5 * y ^ 2 - 12 * G * M * a ^ 2 * r ^ 5 * y ^ 4 -
        2 * G * M * a ^ 4 * r ^ 3 + 10 * G * M * a ^ 4 * r ^ 3 * y ^ 2 -
        2 * G * M * a ^ 4 * r ^ 3 * y ^ 4 - 6 * G * M * a ^ 4 * r ^ 3 * y ^ 6 +
        6 * G * M * a ^ 6 * r * y ^ 2 - 14 * G * M * a ^ 6 * r * y ^ 4 +
        14 * G * M * a ^ 6 * r * y ^ 6 - 6 * G * M * a ^ 6 * r * y ^ 8 +
        2 * G ^ 2 * M ^ 2 * a ^ 2 * r ^ 4 - 4 * G ^ 2 * M ^ 2 * a ^ 2 * r ^ 4 * y ^ 2 +
        2 * G ^ 2 * M ^ 2 * a ^ 2 * r ^ 4 * y ^ 4 - 12 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 2 +
        24 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 4 - 12 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 6 +
        2 * G ^ 2 * M ^ 2 * a ^ 6 * y ^ 4 - 4 * G ^ 2 * M ^ 2 * a ^ 6 * y ^ 6 +
        2 * G ^ 2 * M ^ 2 * a ^ 6 * y ^ 8) / sigmaKerrY a r y ^ 4 := by
    simp only [dgammaKerrY, dgammaKerrY_r1, gammaKerrY, gammaKerrY_1, Matrix.of_apply]
    field_simp [hS]; simp only [sigmaKerrY, deltaKerr, s2Kerr]; ring
  have hp2 : dgammaKerrY G M a r y 2 2 3 3 +
      (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 3 3 =
      (r ^ 8 - 3 * r ^ 8 * y ^ 2 + a ^ 2 * r ^ 6 - 9 * a ^ 2 * r ^ 6 * y ^ 4 +
        3 * a ^ 4 * r ^ 4 * y ^ 2 - 6 * a ^ 4 * r ^ 4 * y ^ 4 - 9 * a ^ 4 * r ^ 4 * y ^ 6 +
        3 * a ^ 6 * r ^ 2 * y ^ 4 - 8 * a ^ 6 * r ^ 2 * y ^ 6 - 3 * a ^ 6 * r ^ 2 * y ^ 8 +
        a ^ 8 * y ^ 6 - 3 * a ^ 8 * y ^ 8 + 4 * G * M * a ^ 2 * r ^ 5 -
        24 * G * M * a ^ 2 * r ^ 5 * y ^ 2 + 20 * G * M * a ^ 2 * r ^ 5 * y ^ 4 +
        2 * G * M * a ^ 4 * r ^ 3 - 18 * G * M * a ^ 4 * r ^ 3 * y ^ 2 -
        2 * G * M * a ^ 4 * r ^ 3 * y ^ 4 + 18 * G * M * a ^ 4 * r ^ 3 * y ^ 6 -
        6 * G * M * a ^ 6 * r * y ^ 2 + 2 * G * M * a ^ 6 * r * y ^ 4 -
        2 * G * M * a ^ 6 * r * y ^ 6 + 6 * G * M * a ^ 6 * r * y ^ 8) /
        sigmaKerrY a r y ^ 4 := by
    simp only [dgammaKerrY, dgammaKerrY_y2, gammaKerrY, gammaKerrY_2, Matrix.of_apply]
    field_simp [hS]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_1 : gammaKerrY G M a r y 0 3 1 * gammaKerrY G M a r y 1 3 0 +
      gammaKerrY G M a r y 3 3 1 * gammaKerrY G M a r y 1 3 3 =
      (-r ^ 8 + r ^ 8 * y ^ 2 - 3 * a ^ 2 * r ^ 6 * y ^ 2 + 3 * a ^ 2 * r ^ 6 * y ^ 4 -
        3 * a ^ 4 * r ^ 4 * y ^ 4 + 3 * a ^ 4 * r ^ 4 * y ^ 6 - a ^ 6 * r ^ 2 * y ^ 6 +
        a ^ 6 * r ^ 2 * y ^ 8 + 2 * G * M * r ^ 7 - 2 * G * M * r ^ 7 * y ^ 2 +
        2 * G * M * a ^ 2 * r ^ 5 - 2 * G * M * a ^ 2 * r ^ 5 * y ^ 4 +
        2 * G * M * a ^ 4 * r ^ 3 * y ^ 4 - 2 * G * M * a ^ 4 * r ^ 3 * y ^ 6 -
        2 * G * M * a ^ 6 * r * y ^ 4 + 4 * G * M * a ^ 6 * r * y ^ 6 -
        2 * G * M * a ^ 6 * r * y ^ 8 + G ^ 2 * M ^ 2 * a ^ 2 * r ^ 4 -
        2 * G ^ 2 * M ^ 2 * a ^ 2 * r ^ 4 * y ^ 2 + G ^ 2 * M ^ 2 * a ^ 2 * r ^ 4 * y ^ 4 -
        2 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 2 + 4 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 4 -
        2 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 6 + G ^ 2 * M ^ 2 * a ^ 6 * y ^ 4 -
        2 * G ^ 2 * M ^ 2 * a ^ 6 * y ^ 6 + G ^ 2 * M ^ 2 * a ^ 6 * y ^ 8) /
        sigmaKerrY a r y ^ 4 := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hDe]; simp only [sigmaKerrY, s2Kerr]; ring
  have hp4_2 : gammaKerrY G M a r y 0 3 2 * gammaKerrY G M a r y 2 3 0 +
      gammaKerrY G M a r y 3 3 2 * gammaKerrY G M a r y 2 3 3 =
      (-r ^ 8 * y ^ 2 - a ^ 2 * r ^ 6 * y ^ 2 - 3 * a ^ 2 * r ^ 6 * y ^ 4 -
        3 * a ^ 4 * r ^ 4 * y ^ 4 - 3 * a ^ 4 * r ^ 4 * y ^ 6 - 3 * a ^ 6 * r ^ 2 * y ^ 6 -
        a ^ 6 * r ^ 2 * y ^ 8 - a ^ 8 * y ^ 8 - 6 * G * M * a ^ 2 * r ^ 5 * y ^ 2 +
        6 * G * M * a ^ 2 * r ^ 5 * y ^ 4 - 4 * G * M * a ^ 4 * r ^ 3 * y ^ 2 -
        4 * G * M * a ^ 4 * r ^ 3 * y ^ 4 + 8 * G * M * a ^ 4 * r ^ 3 * y ^ 6 -
        4 * G * M * a ^ 6 * r * y ^ 4 + 2 * G * M * a ^ 6 * r * y ^ 6 +
        2 * G * M * a ^ 6 * r * y ^ 8 - 4 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 2 +
        8 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 4 - 4 * G ^ 2 * M ^ 2 * a ^ 4 * r ^ 2 * y ^ 6) /
        sigmaKerrY a r y ^ 4 := by
    simp only [gammaKerrY, gammaKerrY_0, gammaKerrY_2, gammaKerrY_3, Matrix.of_apply]
    field_simp [hS, hs]; simp only [sigmaKerrY, s2Kerr]; ring
  have hsplit : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 3 3 =
      (dgammaKerrY G M a r y 1 1 3 3 + (2 * r / sigmaKerrY a r y) * gammaKerrY G M a r y 1 3 3) +
      (dgammaKerrY G M a r y 2 2 3 3 + (2 * a ^ 2 * y / sigmaKerrY a r y) * gammaKerrY G M a r y 2 3 3) -
      2 * (gammaKerrY G M a r y 0 3 1 * gammaKerrY G M a r y 1 3 0 +
        gammaKerrY G M a r y 3 3 1 * gammaKerrY G M a r y 1 3 3 +
        (gammaKerrY G M a r y 0 3 2 * gammaKerrY G M a r y 2 3 0 +
          gammaKerrY G M a r y 3 3 2 * gammaKerrY G M a r y 2 3 3)) := by
    have htr1 := gammaKerrY_trace_1_symm G M a r y hS hDe hs
    have htr2 := gammaKerrY_trace_2_symm G M a r y hS hDe hs
    have hsplit_raw : ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 3 3 =
        (dgammaKerrY G M a r y 1 1 3 3 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 1) * gammaKerrY G M a r y 1 3 3) +
        (dgammaKerrY G M a r y 2 2 3 3 +
          (∑ l : Fin 4, gammaKerrY G M a r y l l 2) * gammaKerrY G M a r y 2 3 3) -
        2 * (gammaKerrY G M a r y 0 3 1 * gammaKerrY G M a r y 1 3 0 +
          gammaKerrY G M a r y 3 3 1 * gammaKerrY G M a r y 1 3 3 +
          (gammaKerrY G M a r y 0 3 2 * gammaKerrY G M a r y 2 3 0 +
            gammaKerrY G M a r y 3 3 2 * gammaKerrY G M a r y 2 3 3)) := by
      have hd0 : ∀ m n : Fin 4, dgammaKerrY G M a r y 0 m 3 n = 0 := fun _ _ => rfl
      have hd3 : ∀ l m : Fin 4, dgammaKerrY G M a r y 3 l 3 m = 0 := fun _ _ => rfl
      have hg00 : gammaKerrY G M a r y 0 3 0 = 0 := rfl
      have hg03 : gammaKerrY G M a r y 0 3 3 = 0 := rfl
      have hg11 : gammaKerrY G M a r y 1 3 1 = 0 := rfl
      have hg12 : gammaKerrY G M a r y 1 3 2 = 0 := rfl
      have hg21 : gammaKerrY G M a r y 2 3 1 = 0 := rfl
      have hg22 : gammaKerrY G M a r y 2 3 2 = 0 := rfl
      have hg30 : gammaKerrY G M a r y 3 3 0 = 0 := rfl
      have hg33 : gammaKerrY G M a r y 3 3 3 = 0 := rfl
      unfold ricci4
      simp only [Fin.sum_univ_four, hd0, hd3, hg00, hg03, hg11, hg12, hg21, hg22, hg30, hg33,
        mul_zero, add_zero, zero_add, sub_zero]
      ring
    rw [hsplit_raw, htr1, htr2]
  rw [hsplit, hp1, hp2, hp4_1, hp4_2]
  ring

private lemma ricciKerrY_symm_diff (G M a r y : ℝ) (i j : Fin 4) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) j i -
      ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) i j =
      (∑ l : Fin 4, dgammaKerrY G M a r y j l i l) -
        ∑ l : Fin 4, dgammaKerrY G M a r y i l j l := by
  unfold ricci4
  have h1 : ∑ l : Fin 4, dgammaKerrY G M a r y l l j i =
      ∑ l : Fin 4, dgammaKerrY G M a r y l l i j :=
    Finset.sum_congr rfl fun l _ => dgammaKerrY_symm G M a r y l l j i
  have h2 : ∑ l : Fin 4, ∑ sig : Fin 4,
        gammaKerrY G M a r y l l sig * gammaKerrY G M a r y sig j i =
      ∑ l : Fin 4, ∑ sig : Fin 4,
        gammaKerrY G M a r y l l sig * gammaKerrY G M a r y sig i j := by
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun sig _ => ?_
    rw [gammaKerrY_symm G M a r y sig j i]
  have h3 : ∑ l : Fin 4, ∑ sig : Fin 4,
        gammaKerrY G M a r y l i sig * gammaKerrY G M a r y sig j l =
      ∑ l : Fin 4, ∑ sig : Fin 4,
        gammaKerrY G M a r y l j sig * gammaKerrY G M a r y sig i l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sig _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

private lemma ricciKerrY_30 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 3 0 = 0 := by
  have hd := ricciKerrY_symm_diff G M a r y 0 3
  have hz3 : ∀ l : Fin 4, dgammaKerrY G M a r y 3 l 0 l = 0 := fun l => by
    fin_cases l <;> simp [dgammaKerrY]
  have hz0 : ∀ l : Fin 4, dgammaKerrY G M a r y 0 l 3 l = 0 := fun l => by
    fin_cases l <;> simp [dgammaKerrY]
  simp only [hz3, hz0, Finset.sum_const_zero, sub_zero] at hd
  linarith [ricciKerrY_03 G M a r y hS hDe hs]

private lemma ricciKerrY_21 (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) 2 1 = 0 := by
  have hd := ricciKerrY_symm_diff G M a r y 1 2
  have htr12 := (dgammaKerrY_trace_y G M a r y hS hDe hs).2.1
  have htr21 := (dgammaKerrY_trace_r G M a r y hS hDe hs).2.2.1
  rw [htr12, htr21, sub_self] at hd
  linarith [ricciKerrY_12 G M a r y hS hDe hs]

private lemma ricciKerrY_all_zero (G M a r y : ℝ)
    (hS : sigmaKerrY a r y ≠ 0) (hDe : deltaKerr G M a r ≠ 0) (hs : s2Kerr y ≠ 0) :
    ∀ mu nu : Fin 4, ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) mu nu = 0 := by
  intro mu nu
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl
  · exact ricciKerrY_00 G M a r y hS hDe hs
  · simp [ricci4, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      dgammaKerrY, dgammaKerrY_r0, dgammaKerrY_r1, dgammaKerrY_r2, dgammaKerrY_r3,
      dgammaKerrY_y2, Fin.sum_univ_four]
  · simp [ricci4, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y0, dgammaKerrY_y1, dgammaKerrY_y2,
      dgammaKerrY_y3, Fin.sum_univ_four]
  · exact ricciKerrY_03 G M a r y hS hDe hs
  · simp [ricci4, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y2, Fin.sum_univ_four]
  · exact ricciKerrY_11 G M a r y hS hDe hs
  · exact ricciKerrY_12 G M a r y hS hDe hs
  · simp [ricci4, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y2, Fin.sum_univ_four]
  · simp [ricci4, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y2, Fin.sum_univ_four]
  · exact ricciKerrY_21 G M a r y hS hDe hs
  · exact ricciKerrY_22 G M a r y hS hDe hs
  · simp [ricci4, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y2, Fin.sum_univ_four]
  · exact ricciKerrY_30 G M a r y hS hDe hs
  · simp [ricci4, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      dgammaKerrY, dgammaKerrY_r0, dgammaKerrY_r1, dgammaKerrY_r2, dgammaKerrY_r3,
      dgammaKerrY_y2, Fin.sum_univ_four]
  · simp [ricci4, gammaKerrY, gammaKerrY_0, gammaKerrY_1, gammaKerrY_2, gammaKerrY_3,
      dgammaKerrY, dgammaKerrY_r1, dgammaKerrY_y0, dgammaKerrY_y1, dgammaKerrY_y2,
      dgammaKerrY_y3, Fin.sum_univ_four]
  · exact ricciKerrY_33 G M a r y hS hDe hs

private lemma kerr_metric_horizon_laws {G M a : ℝ} (hG : 0 < G) (hM : 0 < M)
    (ha : a ^ 2 ≤ G ^ 2 * M ^ 2) :
    let rp := rKerrPlus G M a
    let rm := rKerrMinus G M a
    (∀ r y : ℝ, sigmaKerrY a r y ≠ 0 → (gKerrYInv G M a r y 1 1 = 0 ↔ deltaKerr G M a r = 0)) ∧
    (∀ r y : ℝ, sigmaKerrY a r y ≠ 0 → (gKerrY G M a r y 0 0 = 0 ↔ r ^ 2 - 2 * G * M * r + a ^ 2 * y ^ 2 = 0)) ∧
    (∀ θ : ℝ, gKerrY G M a (rKerrErgo G M a θ) (Real.cos θ) 0 0 = gttKerrBL G M a (rKerrErgo G M a θ) θ ∧
      gKerrY G M a (rKerrErgo G M a θ) (Real.cos θ) 0 0 = 0) ∧
    (∀ y : ℝ, s2Kerr y ≠ 0 → -gKerrY G M a rp y 0 3 / gKerrY G M a rp y 3 3 = omegaHKerr G M a) ∧
    (∀ y : ℝ, xiKerr G M a ⬝ᵥ (gKerrY G M a rp y *ᵥ xiKerr G M a) = 0) ∧
    (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3 = (rp ^ 2 + a ^ 2) ^ 2 ∧
      Real.sqrt (gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3) = rp ^ 2 + a ^ 2) ∧
    (∫ y in (-1 : ℝ)..1, Real.sqrt (gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3) =
      2 * (rp ^ 2 + a ^ 2)) ∧
    (2 * Real.pi * ∫ y in (-1 : ℝ)..1, Real.sqrt (gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3) =
      areaKerr G M a) ∧
    (HasDerivAt (deltaKerr G M a) (2 * rp - 2 * G * M) rp ∧
      (2 * rp - 2 * G * M) / (2 * (rp ^ 2 + a ^ 2)) = kappaKerr G M a ∧
      rp - rm = 2 * rp - 2 * G * M) := by
  intro rp rm
  have hK := ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring.2.2.1
  have hrp_pos : 0 < rp := (hK G M a 0 hG hM ha).1
  have hdel_rp : deltaKerr G M a rp = 0 := (hK G M a 0 hG hM ha).2.1
  have hrp_sq_den : rp ^ 2 + a ^ 2 ≠ 0 := (by positivity : 0 < rp ^ 2 + a ^ 2).ne'
  have hrp_quad : rp ^ 2 + a ^ 2 = 2 * G * M * rp := by
    unfold deltaKerr at hdel_rp; linarith
  have hS_pos : ∀ y : ℝ, 0 < sigmaKerrY a rp y := fun y => by
    unfold sigmaKerrY; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r y hS
    simp only [gKerrYInv, Matrix.of_apply]
    exact div_eq_zero_iff.trans ⟨fun h => h.resolve_right hS, Or.inl⟩
  · intro r y hS
    simp only [gKerrY, Matrix.of_apply, sigmaKerrY] at hS ⊢
    constructor
    · intro h
      have h1 : 1 - 2 * G * M * r / (r ^ 2 + a ^ 2 * y ^ 2) = 0 := neg_eq_zero.mp h
      field_simp [hS] at h1; linarith
    · intro h
      have h1 : 1 - 2 * G * M * r / (r ^ 2 + a ^ 2 * y ^ 2) = 0 := by
        field_simp [hS]; linarith
      rw [h1, neg_zero]
  · intro θ
    have hKθ := hK G M a θ hG hM ha
    have hre_pos : 0 < rKerrErgo G M a θ := lt_of_lt_of_le hrp_pos hKθ.2.2.1
    have hg0 : gttKerrBL G M a (rKerrErgo G M a θ) θ = 0 := hKθ.2.2.2.2.1 hre_pos
    have heq : gKerrY G M a (rKerrErgo G M a θ) (Real.cos θ) 0 0 =
        gttKerrBL G M a (rKerrErgo G M a θ) θ := by
      simp [gKerrY, gttKerrBL, sigmaKerrY]
    exact ⟨heq, heq.trans hg0⟩
  · intro y hs
    have hS0 : sigmaKerrY a rp y ≠ 0 := (hS_pos y).ne'
    have h03 : gKerrY G M a rp y 0 3 =
        -(rp ^ 2 + a ^ 2) * a * s2Kerr y / sigmaKerrY a rp y := by
      simp only [gKerrY, Matrix.of_apply]
      linear_combination (a * s2Kerr y / sigmaKerrY a rp y) * hrp_quad
    have h33 : gKerrY G M a rp y 3 3 =
        (rp ^ 2 + a ^ 2) ^ 2 * s2Kerr y / sigmaKerrY a rp y := by
      simp only [gKerrY, Matrix.of_apply, hdel_rp]; ring
    change -gKerrY G M a rp y 0 3 / gKerrY G M a rp y 3 3 = a / (rp ^ 2 + a ^ 2)
    rw [h03, h33]
    field_simp [hS0, hs, hrp_sq_den]
  · intro y
    have hS0 : sigmaKerrY a rp y ≠ 0 := (hS_pos y).ne'
    have h00 : gKerrY G M a rp y 0 0 =
        -(1 - (rp ^ 2 + a ^ 2) / sigmaKerrY a rp y) := by
      simp only [gKerrY, Matrix.of_apply]
      linear_combination -(1 / sigmaKerrY a rp y) * hrp_quad
    have h03 : gKerrY G M a rp y 0 3 =
        -(rp ^ 2 + a ^ 2) * a * s2Kerr y / sigmaKerrY a rp y := by
      simp only [gKerrY, Matrix.of_apply]
      linear_combination (a * s2Kerr y / sigmaKerrY a rp y) * hrp_quad
    have h33 : gKerrY G M a rp y 3 3 =
        (rp ^ 2 + a ^ 2) ^ 2 * s2Kerr y / sigmaKerrY a rp y := by
      simp only [gKerrY, Matrix.of_apply, hdel_rp]; ring
    change ![1, 0, 0, a / (rp ^ 2 + a ^ 2)] ⬝ᵥ
      (gKerrY G M a rp y *ᵥ ![1, 0, 0, a / (rp ^ 2 + a ^ 2)]) = 0
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have h01 : gKerrY G M a rp y 0 1 = 0 := rfl
    have h02 : gKerrY G M a rp y 0 2 = 0 := rfl
    have h30 : gKerrY G M a rp y 3 0 =
        -(rp ^ 2 + a ^ 2) * a * s2Kerr y / sigmaKerrY a rp y := h03
    have h31 : gKerrY G M a rp y 3 1 = 0 := rfl
    have h32 : gKerrY G M a rp y 3 2 = 0 := rfl
    rw [h00, h01, h02, h03, h30, h31, h32, h33]
    field_simp [hS0, hrp_sq_den]
    simp only [sigmaKerrY, s2Kerr]; ring
  · have hprod : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3 = (rp ^ 2 + a ^ 2) ^ 2 ∧
        Real.sqrt (gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3) = rp ^ 2 + a ^ 2 := by
      intro y hy
      have hs : s2Kerr y ≠ 0 := by
        unfold s2Kerr; nlinarith [hy.1, hy.2]
      have hS0 : sigmaKerrY a rp y ≠ 0 := (hS_pos y).ne'
      have hsq : gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3 = (rp ^ 2 + a ^ 2) ^ 2 := by
        simp only [gKerrY, Matrix.of_apply, hdel_rp]
        field_simp [hS0, hs]; ring
      refine ⟨hsq, ?_⟩
      rw [hsq, Real.sqrt_sq (by positivity : 0 ≤ rp ^ 2 + a ^ 2)]
    exact hprod
  · have hIoo : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        Real.sqrt (gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3) = rp ^ 2 + a ^ 2 := by
      intro y hy
      have hs : s2Kerr y ≠ 0 := by
        unfold s2Kerr; nlinarith [hy.1, hy.2]
      have hS0 : sigmaKerrY a rp y ≠ 0 := (hS_pos y).ne'
      have hsq : gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3 = (rp ^ 2 + a ^ 2) ^ 2 := by
        simp only [gKerrY, Matrix.of_apply, hdel_rp]
        field_simp [hS0, hs]; ring
      rw [hsq, Real.sqrt_sq (by positivity : 0 ≤ rp ^ 2 + a ^ 2)]
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1) hIoo,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hIoo : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        Real.sqrt (gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3) = rp ^ 2 + a ^ 2 := by
      intro y hy
      have hs : s2Kerr y ≠ 0 := by
        unfold s2Kerr; nlinarith [hy.1, hy.2]
      have hS0 : sigmaKerrY a rp y ≠ 0 := (hS_pos y).ne'
      have hsq : gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3 = (rp ^ 2 + a ^ 2) ^ 2 := by
        simp only [gKerrY, Matrix.of_apply, hdel_rp]
        field_simp [hS0, hs]; ring
      rw [hsq, Real.sqrt_sq (by positivity : 0 ≤ rp ^ 2 + a ^ 2)]
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1) hIoo,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold areaKerr
    change 2 * Real.pi * ((1 - -1) * (rp ^ 2 + a ^ 2)) = 4 * Real.pi * (rp ^ 2 + a ^ 2)
    ring
  · have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 rp := hasDerivAt_id' rp
    have hd : HasDerivAt (deltaKerr G M a) (2 * rp - 2 * G * M) rp := by
      have h := ((hid.fun_pow 2).fun_sub (hid.const_mul (2 * G * M))).add_const (a ^ 2)
      refine h.congr_deriv ?_; simp [Nat.cast_ofNat]
    have hsum : rp + rm = 2 * G * M := by dsimp [rp, rm, rKerrPlus, rKerrMinus]; ring
    have hdiff : rp - rm = 2 * rp - 2 * G * M := by linarith
    refine ⟨hd, ?_, hdiff⟩
    rw [← hdiff]; rfl

/-- **Headline Theorem 2 (`Kerr_4x4VacuumEinstein_HorizonNullKilling_And_InducedArea`, `CRY-146`):**
Closes ALL Audit CS1 gaps on Kerr (`CRY-146`):
1. Exact `4 x 4` Boyer-Lindquist Kerr metric `gKerrY` and inverse `gKerrYInv` (`g * gInv = 1`, `det = -Sigma^2`).
2. Public `HasDerivAt` partials `dgKerrY` (`64` derivatives), exact `64`-component `koszul4 = gammaKerrY`,
   and `HasDerivAt` partials `dgammaKerrY` (`256` derivatives).
3. Full `16`-component vacuum Einstein equations: `ricci4 = 0`, `ricciScalar4 = 0`, and `einstein4 = 0`
   across ALL `mu, nu : Fin 4` whenever `Sigma != 0`, `Delta != 0`, `1 - y^2 != 0`.
4. Metric-derived horizon laws (`g^{rr} = 0 <-> Delta = 0`, `g_{tt} = 0 <-> r^2 - 2 G M r + a^2 y^2 = 0`,
   `-g_{03}(r_+)/g_{33}(r_+) = omegaHKerr` for all `y in (-1, 1)`, null Killing generator `xiKerr` on `r = r_+`,
   Mathlib `intervalIntegral` horizon area `4 pi (r_+^2 + a^2) = areaKerr`, surface gravity from `HasDerivAt deltaKerr`,
   Kerr Smarr law, and `HasDerivAt` First Law `dM/dS = T_H, dM/dJ = Omega_H`). -/
theorem Kerr_4x4VacuumEinstein_HorizonNullKilling_And_InducedArea :
    (∀ G M a r y t φ : ℝ,
      sigmaKerrY a r y ≠ 0 → deltaKerr G M a r ≠ 0 → s2Kerr y ≠ 0 →
      gKerrY G M a r y * gKerrYInv G M a r y = 1 ∧
      (gKerrY G M a r y).det = -(sigmaKerrY a r y) ^ 2 ∧
      (∀ mu nu : Fin 4,
        HasDerivAt (fun _ => gKerrY G M a r y mu nu) (dgKerrY G M a r y 0 mu nu) t ∧
        HasDerivAt (fun ρ => gKerrY G M a ρ y mu nu) (dgKerrY G M a r y 1 mu nu) r ∧
        HasDerivAt (fun η => gKerrY G M a r η mu nu) (dgKerrY G M a r y 2 mu nu) y ∧
        HasDerivAt (fun _ => gKerrY G M a r y mu nu) (dgKerrY G M a r y 3 mu nu) φ) ∧
      (∀ lam mu nu : Fin 4,
        koszul4 (gKerrYInv G M a r y) (dgKerrY G M a r y) lam mu nu = gammaKerrY G M a r y lam mu nu) ∧
      (∀ lam mu nu : Fin 4,
        HasDerivAt (fun _ => gammaKerrY G M a r y lam mu nu) (dgammaKerrY G M a r y 0 lam mu nu) t ∧
        HasDerivAt (fun ρ => gammaKerrY G M a ρ y lam mu nu) (dgammaKerrY G M a r y 1 lam mu nu) r ∧
        HasDerivAt (fun η => gammaKerrY G M a r η lam mu nu) (dgammaKerrY G M a r y 2 lam mu nu) y ∧
        HasDerivAt (fun _ => gammaKerrY G M a r y lam mu nu) (dgammaKerrY G M a r y 3 lam mu nu) φ) ∧
      (∀ mu nu : Fin 4, ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) mu nu = 0) ∧
      ricciScalar4 (gKerrYInv G M a r y)
        (ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y)) = 0 ∧
      (∀ mu nu : Fin 4,
        einstein4 (gKerrY G M a r y) (gKerrYInv G M a r y)
          (gammaKerrY G M a r y) (dgammaKerrY G M a r y) mu nu = 0)) ∧
    (∀ G M a : ℝ, 0 < G → 0 < M → a ^ 2 ≤ G ^ 2 * M ^ 2 →
      let rp := rKerrPlus G M a
      (∀ r y : ℝ, sigmaKerrY a r y ≠ 0 → (gKerrYInv G M a r y 1 1 = 0 ↔ deltaKerr G M a r = 0)) ∧
      (∀ r y : ℝ, sigmaKerrY a r y ≠ 0 → (gKerrY G M a r y 0 0 = 0 ↔ r ^ 2 - 2 * G * M * r + a ^ 2 * y ^ 2 = 0)) ∧
      (∀ θ : ℝ, gKerrY G M a (rKerrErgo G M a θ) (Real.cos θ) 0 0 = gttKerrBL G M a (rKerrErgo G M a θ) θ ∧
        gKerrY G M a (rKerrErgo G M a θ) (Real.cos θ) 0 0 = 0) ∧
      (∀ y : ℝ, s2Kerr y ≠ 0 → -gKerrY G M a rp y 0 3 / gKerrY G M a rp y 3 3 = omegaHKerr G M a) ∧
      (∀ y : ℝ, xiKerr G M a ⬝ᵥ (gKerrY G M a rp y *ᵥ xiKerr G M a) = 0) ∧
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3 = (rp ^ 2 + a ^ 2) ^ 2) ∧
      (2 * Real.pi * ∫ y in (-1 : ℝ)..1, Real.sqrt (gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3) =
        areaKerr G M a) ∧
      HasDerivAt (deltaKerr G M a) (2 * rp - 2 * G * M) rp ∧
      (2 * rp - 2 * G * M) / (2 * (rp ^ 2 + a ^ 2)) = kappaKerr G M a ∧
      M = 2 * tempHKerr G M a * entropyKerr G M a + 2 * omegaHKerr G M a * (M * a) ∧
      HasDerivAt (fun s => M_Kerr_SJ G s (M * a)) (tempHKerr G M a) (entropyKerr G M a) ∧
      HasDerivAt (fun j => M_Kerr_SJ G (entropyKerr G M a) j) (omegaHKerr G M a) (M * a)) := by
  refine ⟨?_, ?_⟩
  · intro G M a r y t φ hS hDe hs
    obtain ⟨hgr, hgy⟩ := dgKerrY_hasDerivAt_all G M a r y hS hDe hs
    obtain ⟨hct, hcr, hcy, hcφ⟩ := gammaKerrY_hasDerivAt_all G M a r y t φ hS hDe hs
    have hkos : ∀ lam mu nu : Fin 4,
        koszul4 (gKerrYInv G M a r y) (dgKerrY G M a r y) lam mu nu = gammaKerrY G M a r y lam mu nu := by
      intro lam mu nu
      rcases fin4_cases lam with rfl | rfl | rfl | rfl
      · exact koszul4_kerr_0 G M a r y hS hDe mu nu
      · exact koszul4_kerr_1 G M a r y hS hDe hs mu nu
      · exact koszul4_kerr_2 G M a r y hS hDe hs mu nu
      · exact koszul4_kerr_3 G M a r y hS hDe hs mu nu
    have hric : ∀ mu nu : Fin 4, ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y) mu nu = 0 :=
      ricciKerrY_all_zero G M a r y hS hDe hs
    have hR0 : ricciScalar4 (gKerrYInv G M a r y)
        (ricci4 (gammaKerrY G M a r y) (dgammaKerrY G M a r y)) = 0 := by
      unfold ricciScalar4
      simp [hric]
    have hE0 : ∀ mu nu : Fin 4,
        einstein4 (gKerrY G M a r y) (gKerrYInv G M a r y)
          (gammaKerrY G M a r y) (dgammaKerrY G M a r y) mu nu = 0 := by
      intro mu nu
      unfold einstein4
      dsimp only
      rw [hR0, hric mu nu]
      ring
    refine ⟨gKerrY_mul_inv G M a r y hS hDe hs, gKerrY_det G M a r y hS hDe hs, ?_, hkos, ?_, hric, hR0, hE0⟩
    · intro mu nu
      refine ⟨?_, hgr mu nu, hgy mu nu, ?_⟩
      · simp [dgKerrY]; exact hasDerivAt_const t _
      · simp [dgKerrY]; exact hasDerivAt_const φ _
    · intro lam mu nu
      exact ⟨hct lam mu nu, hcr lam mu nu, hcy lam mu nu, hcφ lam mu nu⟩
  · intro G M a hG hM ha
    obtain ⟨h11, h00, hergo, hom, hnull, hprod, _, harea, hdDel, hkap, _⟩ :=
      kerr_metric_horizon_laws hG hM ha
    obtain ⟨_, _, _, _, _, _, _, _, hsm, hdS, hdJ⟩ :=
      ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring.2.2.1 G M a 0 hG hM ha
    exact ⟨h11, h00, hergo, hom, hnull, fun y hy => (hprod y hy).1, harea, hdDel, hkap, hsm, hdS, hdJ⟩

/-! ## §3. Complete Closure of Lense-Thirring Frame Dragging & Quaternionic `E_1` Precession (`CRY-073`) -/

/-- Exact `27`-component second spatial partial derivatives `d_j d_a (g0_Kerr)_b`. -/
noncomputable def ddg0All_Kerr (G : ℝ) (J x : Fin 3 → ℝ) (j a b : Fin 3) : ℝ :=
  let r2 := Core.dot3R x x
  let r := NewtonAndRedshift.rNorm3 x
  let da_b := CoulombAndPeierls.cross3 J (Pi.single a (1 : ℝ)) b
  let dj_b := CoulombAndPeierls.cross3 J (Pi.single j (1 : ℝ)) b
  let c_b := CoulombAndPeierls.cross3 J x b
  let del_ja : ℝ := if j = a then 1 else 0
  (2 * G / r ^ 7) *
    (3 * x j * r2 * da_b + 3 * r2 * x a * dj_b + (3 * r2 * del_ja - 15 * x j * x a) * c_b)

/-- Diagonal second spatial partial derivatives `d_j^2 (g0_Kerr)_k` for Laplacian `Delta g_0`. -/
noncomputable def ddg0_Kerr (G : ℝ) (J x : Fin 3 → ℝ) (j k : Fin 3) : ℝ :=
  ddg0All_Kerr G J x j j k

/-- Matrix entry helper for weak-field gravitomagnetic perturbation `h_{0, k+1} = h_{k+1, 0} = g0_Kerr k`. -/
noncomputable def hLT4_mat (G : ℝ) (J x : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 => g0_Kerr G J x 0
  | 0, 2 | 2, 0 => g0_Kerr G J x 1
  | 0, 3 | 3, 0 => g0_Kerr G J x 2
  | _, _ => 0

/-- Weak-field `4 x 4` gravitomagnetic perturbation `h_{0, k+1} = h_{k+1, 0} = g0_Kerr k`. -/
noncomputable def hLT4 (G : ℝ) (J x : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (hLT4_mat G J x)

/-- Weak-field `4 x 4` Lense-Thirring metric `gLT4 = eta4 + hLT4`. -/
noncomputable def gLT4 (G : ℝ) (J x : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  SpecialRelativity.eta4 + hLT4 G J x

/-- Spatial block helper for first coordinate partial derivatives `d_{j+1} (gLT4)_{alpha beta}`. -/
noncomputable def dhLT4_sp (G : ℝ) (J x : Fin 3 → ℝ) (j : Fin 3) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 => dg0_Kerr G J x j 0
  | 0, 2 | 2, 0 => dg0_Kerr G J x j 1
  | 0, 3 | 3, 0 => dg0_Kerr G J x j 2
  | _, _ => 0

/-- First coordinate partial derivatives `d_mu (gLT4)_{alpha beta}` (`0` for `mu = 0`). -/
noncomputable def dhLT4 (G : ℝ) (J x : Fin 3 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 0
  | 1 => Matrix.of (dhLT4_sp G J x 0)
  | 2 => Matrix.of (dhLT4_sp G J x 1)
  | 3 => Matrix.of (dhLT4_sp G J x 2)

/-- Spatial block helper for second coordinate partial derivatives `d_{j+1} d_{a+1} (gLT4)_{mu nu}`. -/
noncomputable def ddhLT4_sp (G : ℝ) (J x : Fin 3 → ℝ) (j a : Fin 3) : Fin 4 → Fin 4 → ℝ
  | 0, 1 | 1, 0 => ddg0All_Kerr G J x j a 0
  | 0, 2 | 2, 0 => ddg0All_Kerr G J x j a 1
  | 0, 3 | 3, 0 => ddg0All_Kerr G J x j a 2
  | _, _ => 0

/-- Second coordinate partial derivatives `d_alpha d_a (gLT4)_{mu nu}`. -/
noncomputable def ddhLT4 (G : ℝ) (J x : Fin 3 → ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, _ => 0
  | _, 0 => 0
  | 1, 1 => Matrix.of (ddhLT4_sp G J x 0 0)
  | 1, 2 => Matrix.of (ddhLT4_sp G J x 0 1)
  | 1, 3 => Matrix.of (ddhLT4_sp G J x 0 2)
  | 2, 1 => Matrix.of (ddhLT4_sp G J x 1 0)
  | 2, 2 => Matrix.of (ddhLT4_sp G J x 1 1)
  | 2, 3 => Matrix.of (ddhLT4_sp G J x 1 2)
  | 3, 1 => Matrix.of (ddhLT4_sp G J x 2 0)
  | 3, 2 => Matrix.of (ddhLT4_sp G J x 2 1)
  | 3, 3 => Matrix.of (ddhLT4_sp G J x 2 2)
  | _, _ => 0

/-- Coordinate partial derivatives `d_alpha Gamma^{(1) lam}_{mu nu} = koszul4 eta4 (ddhLT4 alpha)`
of the linearized Lense-Thirring Christoffel symbols. -/
noncomputable def dgammaLT4 (G : ℝ) (J x : Fin 3 → ℝ) (alpha lam mu nu : Fin 4) : ℝ :=
  koszul4 SpecialRelativity.eta4 (ddhLT4 G J x alpha) lam mu nu

/-- Exact closed-form `C^1` Rodrigues gyroscope precession orbit solving `S'(t) = omega x S(t)`. -/
noncomputable def gyroOrbit (ω S0 : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  let Ω := NewtonAndRedshift.rNorm3 ω
  if Ω = 0 then S0
  else
    let n : Fin 3 → ℝ := fun i => ω i / Ω
    let c := Real.cos (Ω * t)
    let s := Real.sin (Ω * t)
    let cr := CoulombAndPeierls.cross3 n S0
    let nds := Core.dot3R n S0
    fun i => c * S0 i + s * cr i + (1 - c) * nds * n i

/-- Unit `E_1` `SU(2)` quaternion trajectory `q(t) = cos(|omega| t / 2) + sin(|omega| t / 2) n_hat`
solving `q'(t) = (1/2) (0, omega) * q(t)`. -/
noncomputable def quatSpinOrbit (ω : Fin 3 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let Ω := NewtonAndRedshift.rNorm3 ω
  if Ω = 0 then ![1, 0, 0, 0]
  else
    let c := Real.cos (Ω * t / 2)
    let s := Real.sin (Ω * t / 2)
    ![c, s * (ω 0 / Ω), s * (ω 1 / Ω), s * (ω 2 / Ω)]

/-- Second-order `12`-neighbor `FCC12` discrete spatial gradient `(1 / (8 h)) sum_e e_i f(x + h e)`. -/
noncomputable def gradFCC12 (f : (Fin 3 → ℝ) → ℝ) (h : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (1 / (8 * h)) * ∑ e : Fin 12,
    (Core.fccShiftsZ e i : ℝ) * f (fun k => x k + h * (Core.fccShiftsZ e k : ℝ))

/-- Second-order `12`-neighbor `FCC12` discrete curl `curl3 (gradFCC12 A_k)`. -/
noncomputable def curlFCC12 (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (h : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  curl3 (fun j k => gradFCC12 (fun y => A y k) h x j)

private lemma cross3_update_deriv (J x : Fin 3 → ℝ) (j k : Fin 3) :
    HasDerivAt (fun s => CoulombAndPeierls.cross3 J (Function.update x j (x j + s)) k)
      (CoulombAndPeierls.cross3 J (Pi.single j (1 : ℝ)) k) 0 := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id' 0
  have hu : ∀ m : Fin 3,
      HasDerivAt (fun s => Function.update x j (x j + s) m)
        ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) m) 0 := by
    intro m
    by_cases hm : m = j
    · subst hm
      have h1 := hid.const_add (x m)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Function.update])).congr_deriv ?_
      simp
    · refine ((hasDerivAt_const 0 (x m)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Function.update, hm])).congr_deriv ?_
      simp [hm]
  rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [CoulombAndPeierls.cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact (((hu 2).const_mul (J 1)).fun_sub ((hu 1).const_mul (J 2))).congr_deriv (by ring)
  · exact (((hu 0).const_mul (J 2)).fun_sub ((hu 2).const_mul (J 0))).congr_deriv (by ring)
  · exact (((hu 1).const_mul (J 0)).fun_sub ((hu 0).const_mul (J 1))).congr_deriv (by ring)

private lemma dot3R_update_deriv (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s => Core.dot3R (Function.update x j (x j + s)) (Function.update x j (x j + s)))
      (2 * x j) 0 := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id' 0
  have hu : ∀ m : Fin 3,
      HasDerivAt (fun s => Function.update x j (x j + s) m)
        ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) m) 0 := by
    intro m
    by_cases hm : m = j
    · subst hm
      have h1 := hid.const_add (x m)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Function.update])).congr_deriv ?_; simp
    · refine ((hasDerivAt_const 0 (x m)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Function.update, hm])).congr_deriv ?_; simp [hm]
  have hp := hasDerivAt_dot3R_pair hu hu
  refine hp.congr_deriv ?_
  have hup0 : Function.update x j (x j + 0) = x := by simp
  rw [hup0]
  unfold Core.dot3R
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp [Fin.sum_univ_three]; ring)

private lemma rNorm3_update_deriv (x : Fin 3 → ℝ) (hx : NewtonAndRedshift.rNorm3 x ≠ 0) (j : Fin 3) :
    HasDerivAt (fun s => NewtonAndRedshift.rNorm3 (Function.update x j (x j + s)))
      (x j / NewtonAndRedshift.rNorm3 x) 0 := by
  have hd_pos : 0 < Core.dot3R (Function.update x j (x j + 0)) (Function.update x j (x j + 0)) := by
    simpa using dot3R_self_pos hx
  have hsq := (dot3R_update_deriv x j).sqrt hd_pos.ne'
  refine hsq.congr_deriv ?_
  have hup0 : Function.update x j (x j + 0) = x := by simp
  rw [hup0]
  change 2 * x j / (2 * NewtonAndRedshift.rNorm3 x) = x j / NewtonAndRedshift.rNorm3 x
  field_simp [hx]

private lemma g0_Kerr_hasDerivAt (G : ℝ) (J x : Fin 3 → ℝ)
    (hx : NewtonAndRedshift.rNorm3 x ≠ 0) (j k : Fin 3) :
    HasDerivAt (fun s => g0_Kerr G J (Function.update x j (x j + s)) k)
      (dg0_Kerr G J x j k) 0 := by
  have hr_d := rNorm3_update_deriv x hx j
  have hr3_d : HasDerivAt (fun s => NewtonAndRedshift.rNorm3 (Function.update x j (x j + s)) ^ 3)
      (3 * NewtonAndRedshift.rNorm3 x * x j) 0 := by
    have h := hr_d.fun_pow 3
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    have hup0 : Function.update x j (x j + 0) = x := by simp
    rw [hup0]; field_simp [hx]
  have hc_d := (cross3_update_deriv J x j k).const_mul (-2 * G)
  have hr3_ne : NewtonAndRedshift.rNorm3 (Function.update x j (x j + 0)) ^ 3 ≠ 0 := by
    simpa using pow_ne_zero 3 hx
  have hq := hc_d.fun_div hr3_d hr3_ne
  refine hq.congr_deriv ?_
  have hup0 : Function.update x j (x j + 0) = x := by simp
  rw [hup0]
  unfold dg0_Kerr
  rw [← rNorm3_sq]
  field_simp [hx]; ring

private lemma dg0_Kerr_hasDerivAt (G : ℝ) (J x : Fin 3 → ℝ)
    (hx : NewtonAndRedshift.rNorm3 x ≠ 0) (j a b : Fin 3) :
    HasDerivAt (fun s => dg0_Kerr G J (Function.update x j (x j + s)) a b)
      (ddg0All_Kerr G J x j a b) 0 := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id' 0
  have hd_r2 := dot3R_update_deriv x j
  have hr_d := rNorm3_update_deriv x hx j
  have hc_d := cross3_update_deriv J x j b
  have hxa_d : HasDerivAt (fun s => Function.update x j (x j + s) a)
      (if j = a then (1 : ℝ) else 0) 0 := by
    by_cases hja : j = a
    · subst hja
      have h := hid.const_add (x j)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Function.update])).congr_deriv ?_; simp
    · have hne : a ≠ j := Ne.symm hja
      refine ((hasDerivAt_const 0 (x a)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Function.update, hne])).congr_deriv ?_; simp [hja]
  have hnum_d : HasDerivAt
      (fun s => Core.dot3R (Function.update x j (x j + s)) (Function.update x j (x j + s)) *
          CoulombAndPeierls.cross3 J (Pi.single a (1 : ℝ)) b -
        3 * Function.update x j (x j + s) a *
          CoulombAndPeierls.cross3 J (Function.update x j (x j + s)) b)
      (2 * x j * CoulombAndPeierls.cross3 J (Pi.single a (1 : ℝ)) b -
        3 * ((if j = a then (1 : ℝ) else 0) * CoulombAndPeierls.cross3 J x b +
          x a * CoulombAndPeierls.cross3 J (Pi.single j (1 : ℝ)) b)) 0 := by
    have h1 := hd_r2.mul_const (CoulombAndPeierls.cross3 J (Pi.single a (1 : ℝ)) b)
    have h2 := ((hxa_d.const_mul 3).fun_mul hc_d)
    refine (h1.fun_sub h2).congr_deriv ?_
    have hup0 : Function.update x j (x j + 0) = x := by simp
    rw [hup0]; ring
  have hr5_d : HasDerivAt (fun s => NewtonAndRedshift.rNorm3 (Function.update x j (x j + s)) ^ 5)
      (5 * NewtonAndRedshift.rNorm3 x ^ 3 * x j) 0 := by
    have h := hr_d.fun_pow 5
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    have hup0 : Function.update x j (x j + 0) = x := by simp
    rw [hup0]; field_simp [hx]
  have hr5_ne : NewtonAndRedshift.rNorm3 (Function.update x j (x j + 0)) ^ 5 ≠ 0 := by
    simpa using pow_ne_zero 5 hx
  have hq := (hnum_d.const_mul (-2 * G)).fun_div hr5_d hr5_ne
  refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    simp only [dg0_Kerr]; ring)).congr_deriv ?_
  have hup0 : Function.update x j (x j + 0) = x := by simp
  rw [hup0]
  unfold ddg0All_Kerr
  rw [← rNorm3_sq]
  field_simp [hx]; ring

private lemma dg0_Kerr_harmonic_and_div_grad (G : ℝ) (J x : Fin 3 → ℝ)
    (hx : NewtonAndRedshift.rNorm3 x ≠ 0) (k : Fin 3) :
    (∑ j : Fin 3, ddg0_Kerr G J x j k = 0) ∧
    (∑ j : Fin 3, ddg0All_Kerr G J x j k j = 0) := by
  have hr7 : NewtonAndRedshift.rNorm3 x ^ 7 ≠ 0 := pow_ne_zero 7 hx
  refine ⟨?_, ?_⟩
  · unfold ddg0_Kerr ddg0All_Kerr
    rcases fin3_cases k with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_three, CoulombAndPeierls.cross3, Core.dot3R]
        simp [Matrix.cons_val_two]
        field_simp [hx, hr7]; ring
  · unfold ddg0All_Kerr
    rcases fin3_cases k with rfl | rfl | rfl <;>
      · simp only [Fin.sum_univ_three, CoulombAndPeierls.cross3, Core.dot3R]
        simp [Matrix.cons_val_two]
        field_simp [hx, hr7]; ring

private lemma koszul4_eta4_0 (M : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) :
    koszul4 SpecialRelativity.eta4 M 0 mu nu =
      -(1 / 2 : ℝ) * (M mu nu 0 + M nu mu 0 - M 0 mu nu) := by
  simp [koszul4, Fin.sum_univ_four, SpecialRelativity.eta4]
  ring

private lemma koszul4_eta4_succ (M : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (j : Fin 3) (mu nu : Fin 4) :
    koszul4 SpecialRelativity.eta4 M j.succ mu nu =
      (1 / 2 : ℝ) * (M mu nu j.succ + M nu mu j.succ - M j.succ mu nu) := by
  have h0s : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1s : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2s : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp [h0s, h1s, h2s, koszul4, Fin.sum_univ_four, SpecialRelativity.eta4,
        Matrix.cons_val_two, Matrix.cons_val_three]

private lemma ricciLT4_00 (G : ℝ) (J x : Fin 3 → ℝ) :
    ricci4 0 (dgammaLT4 G J x) 0 0 = 0 := by
  have h0s : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1s : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2s : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  unfold ricci4 dgammaLT4
  rw [Fin.sum_univ_four]
  simp only [koszul4_eta4_0]
  simp only [← h0s, ← h1s, ← h2s]
  simp only [koszul4_eta4_succ]
  simp only [h0s, h1s, h2s, ddhLT4, ddhLT4_sp, Matrix.zero_apply, Matrix.of_apply,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  ring

private lemma ricciLT4_0_succ (G : ℝ) (J x : Fin 3 → ℝ)
    (hx : NewtonAndRedshift.rNorm3 x ≠ 0) (k : Fin 3) :
    ricci4 0 (dgammaLT4 G J x) 0 k.succ = 0 := by
  have h0s : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1s : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2s : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have ⟨hlap, hdg⟩ := dg0_Kerr_harmonic_and_div_grad G J x hx k
  have hsum_eq : ricci4 0 (dgammaLT4 G J x) 0 k.succ =
      (1 / 2 : ℝ) * ((∑ j : Fin 3, ddg0All_Kerr G J x j k j) -
        ∑ j : Fin 3, ddg0_Kerr G J x j k) := by
    unfold ricci4 dgammaLT4
    rw [Fin.sum_univ_four]
    rcases fin3_cases k with rfl | rfl | rfl <;>
      · simp only [koszul4_eta4_0]
        simp only [← h0s, ← h1s, ← h2s]
        simp only [koszul4_eta4_succ]
        simp only [h0s, h1s, h2s, ddhLT4, ddhLT4_sp, ddg0_Kerr, Matrix.zero_apply,
          Matrix.of_apply, Fin.sum_univ_three, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, sub_zero]
        ring
  rw [hsum_eq, hdg, hlap, sub_zero, mul_zero]

private lemma ricciLT4_succ_0 (G : ℝ) (J x : Fin 3 → ℝ)
    (hx : NewtonAndRedshift.rNorm3 x ≠ 0) (k : Fin 3) :
    ricci4 0 (dgammaLT4 G J x) k.succ 0 = 0 := by
  have h0s : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1s : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2s : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have ⟨hlap, hdg⟩ := dg0_Kerr_harmonic_and_div_grad G J x hx k
  have hsum_eq : ricci4 0 (dgammaLT4 G J x) k.succ 0 =
      (1 / 2 : ℝ) * ((∑ j : Fin 3, ddg0All_Kerr G J x j k j) -
        ∑ j : Fin 3, ddg0_Kerr G J x j k) := by
    unfold ricci4 dgammaLT4
    rw [Fin.sum_univ_four]
    rcases fin3_cases k with rfl | rfl | rfl <;>
      · simp only [koszul4_eta4_0]
        simp only [← h0s, ← h1s, ← h2s]
        simp only [koszul4_eta4_succ]
        simp only [h0s, h1s, h2s, ddhLT4, ddhLT4_sp, ddg0_Kerr, Matrix.zero_apply,
          Matrix.of_apply, Fin.sum_univ_three, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, sub_zero]
        ring
  rw [hsum_eq, hdg, hlap, sub_zero, mul_zero]

private lemma ricciLT4_sp (G : ℝ) (J x : Fin 3 → ℝ) (i j : Fin 3) :
    ricci4 0 (dgammaLT4 G J x) i.succ j.succ = 0 := by
  have h0s : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1s : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2s : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  unfold ricci4 dgammaLT4
  rw [Fin.sum_univ_four]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp only [koszul4_eta4_0]
      simp only [← h0s, ← h1s, ← h2s]
      simp only [koszul4_eta4_succ]
      simp only [h0s, h1s, h2s, ddhLT4, ddhLT4_sp, Matrix.zero_apply, Matrix.of_apply,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
      ring

private lemma gLT4_koszul_and_linVacuum (G : ℝ) (J x : Fin 3 → ℝ)
    (hx : NewtonAndRedshift.rNorm3 x ≠ 0) :
    (∀ (j : Fin 3) (mu nu : Fin 4),
      HasDerivAt (fun s => gLT4 G J (Function.update x j (x j + s)) mu nu)
        (dhLT4 G J x j.succ mu nu) 0) ∧
    (∀ (j : Fin 3) (lam mu nu : Fin 4),
      HasDerivAt (fun s => koszul4 SpecialRelativity.eta4
        (dhLT4 G J (Function.update x j (x j + s))) lam mu nu)
        (dgammaLT4 G J x j.succ lam mu nu) 0) ∧
    (∀ i j : Fin 3,
      koszul4 SpecialRelativity.eta4 (dhLT4 G J x) i.succ 0 j.succ = gammaLT G J x i j ∧
      koszul4 SpecialRelativity.eta4 (dhLT4 G J x) 0 i.succ j.succ =
        -(1 / 2 : ℝ) * (dg0_Kerr G J x i j + dg0_Kerr G J x j i)) ∧
    (∀ mu nu : Fin 4,
      ricci4 0 (dgammaLT4 G J x) mu nu = 0 ∧
      einstein4 SpecialRelativity.eta4 SpecialRelativity.eta4 0 (dgammaLT4 G J x) mu nu = 0) := by
  have hdg_d : ∀ (j a b : Fin 3),
      HasDerivAt (fun s => dg0_Kerr G J (Function.update x j (x j + s)) a b)
        (ddg0All_Kerr G J x j a b) 0 := fun j a b => dg0_Kerr_hasDerivAt G J x hx j a b
  have h0s : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1s : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2s : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmat : ∀ (j : Fin 3) (mu nu : Fin 4),
        HasDerivAt (fun s => hLT4_mat G J (Function.update x j (x j + s)) mu nu)
          (dhLT4_sp G J x j mu nu) 0 := by
      intro j mu nu
      have hg0 := fun k => g0_Kerr_hasDerivAt G J x hx j k
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
        simp only [hLT4_mat, dhLT4_sp] <;>
        first
        | exact hasDerivAt_const 0 _
        | exact hg0 _
    intro j mu nu
    rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [h0s, h1s, h2s, gLT4, hLT4, dhLT4, Matrix.add_apply, Matrix.of_apply] <;>
      exact (hmat _ mu nu).const_add (SpecialRelativity.eta4 mu nu)
  · have hsp : ∀ (j a : Fin 3) (mu nu : Fin 4),
        HasDerivAt (fun s => dhLT4_sp G J (Function.update x j (x j + s)) a mu nu)
          (ddhLT4_sp G J x j a mu nu) 0 := by
      intro j a mu nu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases nu with rfl | rfl | rfl | rfl <;>
        simp only [dhLT4_sp, ddhLT4_sp] <;>
        first
        | exact hasDerivAt_const 0 _
        | exact hdg_d j a _
    intro j lam mu nu
    have hdd : ∀ (a : Fin 4) (mu' nu' : Fin 4),
        HasDerivAt (fun s => dhLT4 G J (Function.update x j (x j + s)) a mu' nu')
          (ddhLT4 G J x j.succ a mu' nu') 0 := by
      intro a mu' nu'
      rcases fin3_cases j with rfl | rfl | rfl <;>
        rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
        simp only [h0s, h1s, h2s, dhLT4, ddhLT4, Matrix.zero_apply, Matrix.of_apply] <;>
        first
        | exact hasDerivAt_const 0 _
        | exact hsp _ _ mu' nu'
    have hsum : HasDerivAt
        (fun s => (1 / 2 : ℝ) * ∑ rho : Fin 4, SpecialRelativity.eta4 lam rho *
          (dhLT4 G J (Function.update x j (x j + s)) mu nu rho +
           dhLT4 G J (Function.update x j (x j + s)) nu mu rho -
           dhLT4 G J (Function.update x j (x j + s)) rho mu nu))
        ((1 / 2 : ℝ) * ∑ rho : Fin 4, SpecialRelativity.eta4 lam rho *
          (ddhLT4 G J x j.succ mu nu rho +
           ddhLT4 G J x j.succ nu mu rho -
           ddhLT4 G J x j.succ rho mu nu)) 0 := by
      have ht : ∀ rho : Fin 4,
          HasDerivAt (fun s => SpecialRelativity.eta4 lam rho *
            (dhLT4 G J (Function.update x j (x j + s)) mu nu rho +
             dhLT4 G J (Function.update x j (x j + s)) nu mu rho -
             dhLT4 G J (Function.update x j (x j + s)) rho mu nu))
            (SpecialRelativity.eta4 lam rho *
              (ddhLT4 G J x j.succ mu nu rho +
               ddhLT4 G J x j.succ nu mu rho -
               ddhLT4 G J x j.succ rho mu nu)) 0 := fun rho =>
        (((hdd mu nu rho).fun_add (hdd nu mu rho)).fun_sub (hdd rho mu nu)).const_mul _
      have hs := ((ht 0).fun_add (ht 1)).fun_add ((ht 2).fun_add (ht 3))
      refine ((hs.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        rw [Fin.sum_univ_four]; ring)).congr_deriv ?_
      rw [Fin.sum_univ_four]; ring
    dsimp only [dgammaLT4, koszul4]
    exact hsum
  · intro i j
    refine ⟨?_, ?_⟩
    · rw [koszul4_eta4_succ]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [h0s, h1s, h2s, dhLT4, dhLT4_sp, gammaLT]
    · rw [koszul4_eta4_0]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [h0s, h1s, h2s, dhLT4, dhLT4_sp]
  · have hric : ∀ mu nu : Fin 4, ricci4 0 (dgammaLT4 G J x) mu nu = 0 := by
      intro mu nu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases nu with rfl | rfl | rfl | rfl
      · exact ricciLT4_00 G J x
      · exact ricciLT4_0_succ G J x hx 0
      · exact ricciLT4_0_succ G J x hx 1
      · exact ricciLT4_0_succ G J x hx 2
      · exact ricciLT4_succ_0 G J x hx 0
      · exact ricciLT4_sp G J x 0 0
      · exact ricciLT4_sp G J x 0 1
      · exact ricciLT4_sp G J x 0 2
      · exact ricciLT4_succ_0 G J x hx 1
      · exact ricciLT4_sp G J x 1 0
      · exact ricciLT4_sp G J x 1 1
      · exact ricciLT4_sp G J x 1 2
      · exact ricciLT4_succ_0 G J x hx 2
      · exact ricciLT4_sp G J x 2 0
      · exact ricciLT4_sp G J x 2 1
      · exact ricciLT4_sp G J x 2 2
    intro mu nu
    refine ⟨hric mu nu, ?_⟩
    unfold einstein4 ricciScalar4
    simp [hric]

private lemma kerr_weakfield_g0_match (G M a r θ φ : ℝ) (hr : 0 < r) :
    let x : Fin 3 → ℝ :=
      ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]
    let dphi : Fin 3 → ℝ :=
      ![-r * Real.sin θ * Real.sin φ, r * Real.sin θ * Real.cos φ, 0]
    NewtonAndRedshift.rNorm3 x = r ∧
    Core.dot3R (g0_Kerr G ![0, 0, M * a] x) dphi = -2 * G * M * a * Real.sin θ ^ 2 / r ∧
    gKerrY G M a r (Real.cos θ) 0 3 - (-2 * G * M * a * Real.sin θ ^ 2 / r) =
      2 * G * M * a ^ 3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 / (r * (r ^ 2 + a ^ 2 * Real.cos θ ^ 2)) := by
  intro x dphi
  have hsc_t := Real.sin_sq_add_cos_sq θ
  have hsc_p := Real.sin_sq_add_cos_sq φ
  have hx2 : Core.dot3R x x = r ^ 2 := by
    unfold Core.dot3R
    rw [Fin.sum_univ_three]
    dsimp [x]
    linear_combination r ^ 2 * Real.sin θ ^ 2 * hsc_p + r ^ 2 * hsc_t
  have hrnorm : NewtonAndRedshift.rNorm3 x = r := by
    unfold NewtonAndRedshift.rNorm3
    rw [hx2, Real.sqrt_sq hr.le]
  have hdot : Core.dot3R (g0_Kerr G ![0, 0, M * a] x) dphi = -2 * G * M * a * Real.sin θ ^ 2 / r := by
    have hdot_ring : Core.dot3R (g0_Kerr G ![0, 0, M * a] x) dphi =
        -2 * G * M * a * Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) / r := by
      unfold Core.dot3R g0_Kerr CoulombAndPeierls.cross3
      rw [Fin.sum_univ_three, hrnorm]
      dsimp [x, dphi]
      field_simp [hr.ne']; ring
    rw [hdot_ring, hsc_p, mul_one]
  have hdiff : gKerrY G M a r (Real.cos θ) 0 3 - (-2 * G * M * a * Real.sin θ ^ 2 / r) =
      2 * G * M * a ^ 3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 / (r * (r ^ 2 + a ^ 2 * Real.cos θ ^ 2)) := by
    set S := r ^ 2 + a ^ 2 * Real.cos θ ^ 2
    have hS_pos : 0 < S := by dsimp [S]; positivity
    have hS_eq : sigmaKerrY a r (Real.cos θ) = S := rfl
    have hs2 : s2Kerr (Real.cos θ) = Real.sin θ ^ 2 := by
      unfold s2Kerr; linarith [hsc_t]
    simp only [gKerrY, Matrix.of_apply, hS_eq, hs2]
    change _ = 2 * G * M * a ^ 3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 / (r * S)
    field_simp [hr.ne', hS_pos.ne']; dsimp only [S]; ring
  exact ⟨hrnorm, hdot, hdiff⟩

private lemma gyroOrbit_props (ω S0 : Fin 3 → ℝ) :
    gyroOrbit ω S0 0 = S0 ∧
    (∀ t : ℝ, ∀ i : Fin 3,
      HasDerivAt (fun s => gyroOrbit ω S0 s i)
        (CoulombAndPeierls.cross3 ω (gyroOrbit ω S0 t) i) t) ∧
    (∀ t : ℝ, Core.dot3R (gyroOrbit ω S0 t) (gyroOrbit ω S0 t) = Core.dot3R S0 S0) := by
  by_cases hΩ : NewtonAndRedshift.rNorm3 ω = 0
  · have hω0 : ∀ i : Fin 3, ω i = 0 := by
      have hdot0 : Core.dot3R ω ω = 0 := by rw [← rNorm3_sq, hΩ, sq, zero_mul]
      unfold Core.dot3R at hdot0
      rw [Fin.sum_univ_three] at hdot0
      intro i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
    have hconst : ∀ t : ℝ, gyroOrbit ω S0 t = S0 := fun t => by
      simp only [gyroOrbit, hΩ, ↓reduceIte]
    refine ⟨hconst 0, fun t i => ?_, fun t => by rw [hconst t]⟩
    have hcr0 : CoulombAndPeierls.cross3 ω (gyroOrbit ω S0 t) i = 0 := by
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [CoulombAndPeierls.cross3, hω0 0, hω0 1, hω0 2]
    rw [hcr0]
    refine (hasDerivAt_const t (S0 i)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro s; dsimp only; rw [hconst s]
  · have hΩ_ne : NewtonAndRedshift.rNorm3 ω ≠ 0 := hΩ
    set Ω := NewtonAndRedshift.rNorm3 ω
    set n : Fin 3 → ℝ := fun i => ω i / Ω
    have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      have hdot : Core.dot3R ω ω = Ω ^ 2 := rNorm3_sq.symm
      unfold Core.dot3R at hdot
      rw [Fin.sum_univ_three] at hdot
      dsimp [n]
      field_simp [hΩ]; linear_combination hdot
    have hgyro_eq : ∀ t i, gyroOrbit ω S0 t i =
        Real.cos (Ω * t) * S0 i + Real.sin (Ω * t) * CoulombAndPeierls.cross3 n S0 i +
          (1 - Real.cos (Ω * t)) * Core.dot3R n S0 * n i := by
      intro t i
      simp only [gyroOrbit, show NewtonAndRedshift.rNorm3 ω ≠ 0 from hΩ_ne, ↓reduceIte]
      rfl
    have h0 : gyroOrbit ω S0 0 = S0 := by
      ext i; rw [hgyro_eq 0 i]; simp
    have hd : ∀ t : ℝ, ∀ i : Fin 3,
        HasDerivAt (fun s => gyroOrbit ω S0 s i)
          (CoulombAndPeierls.cross3 ω (gyroOrbit ω S0 t) i) t := by
      intro t i
      have hlin : HasDerivAt (fun s : ℝ => Ω * s) Ω t := by
        simpa using (hasDerivAt_id' t).const_mul Ω
      have hc : HasDerivAt (fun s => Real.cos (Ω * s)) (-Real.sin (Ω * t) * Ω) t := by
        simpa [mul_comm] using hlin.cos
      have hs : HasDerivAt (fun s => Real.sin (Ω * s)) (Real.cos (Ω * t) * Ω) t := by
        simpa [mul_comm] using hlin.sin
      have h1mc : HasDerivAt (fun s => 1 - Real.cos (Ω * s)) (Real.sin (Ω * t) * Ω) t := by
        have h := hc.const_sub 1; refine h.congr_deriv ?_; ring
      have hterm := ((hc.mul_const (S0 i)).fun_add (hs.mul_const (CoulombAndPeierls.cross3 n S0 i))).fun_add
        (h1mc.mul_const (Core.dot3R n S0 * n i))
      refine (hterm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        rw [hgyro_eq s i]; ring)).congr_deriv ?_
      rw [show gyroOrbit ω S0 t = fun k => Real.cos (Ω * t) * S0 k +
          Real.sin (Ω * t) * CoulombAndPeierls.cross3 n S0 k +
          (1 - Real.cos (Ω * t)) * Core.dot3R n S0 * n k by ext k; exact hgyro_eq t k]
      have hωn : ∀ k : Fin 3, ω k = Ω * n k := fun k => by
        dsimp [n]; field_simp [hΩ]
      rcases fin3_cases i with rfl | rfl | rfl
      · simp only [CoulombAndPeierls.cross3, Core.dot3R, Fin.sum_univ_three]
        rw [hωn 1, hωn 2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination (Ω * Real.sin (Ω * t) * S0 0) * hn_sq
      · simp only [CoulombAndPeierls.cross3, Core.dot3R, Fin.sum_univ_three]
        rw [hωn 0, hωn 2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination (Ω * Real.sin (Ω * t) * S0 1) * hn_sq
      · simp only [CoulombAndPeierls.cross3, Core.dot3R, Fin.sum_univ_three]
        rw [hωn 0, hωn 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination (Ω * Real.sin (Ω * t) * S0 2) * hn_sq
    have hnorm : ∀ t : ℝ, Core.dot3R (gyroOrbit ω S0 t) (gyroOrbit ω S0 t) = Core.dot3R S0 S0 := by
      intro t
      have hzero : ∀ s : ℝ,
          HasDerivAt (fun u => Core.dot3R (gyroOrbit ω S0 u) (gyroOrbit ω S0 u)) 0 s := by
        intro s
        have hp := hasDerivAt_dot3R_pair (hd s) (hd s)
        refine hp.congr_deriv ?_
        have horth : Core.dot3R (gyroOrbit ω S0 s)
            (CoulombAndPeierls.cross3 ω (gyroOrbit ω S0 s)) = 0 := by
          unfold Core.dot3R CoulombAndPeierls.cross3
          simp [Fin.sum_univ_three, Matrix.cons_val_two]; ring
        have hsym : Core.dot3R (CoulombAndPeierls.cross3 ω (gyroOrbit ω S0 s)) (gyroOrbit ω S0 s) =
            Core.dot3R (gyroOrbit ω S0 s) (CoulombAndPeierls.cross3 ω (gyroOrbit ω S0 s)) := by
          unfold Core.dot3R; simp [Fin.sum_univ_three]; ring
        rw [hsym, horth, add_zero]
      rw [const_all_of_hasDerivAt_zero hzero t 0, h0]
    exact ⟨h0, hd, hnorm⟩

private lemma quatSpinOrbit_props (ω S0 : Fin 3 → ℝ) (t : ℝ) :
    QuaternionicE1GravityAndHorizonWalk.qnormSqR (quatSpinOrbit ω t) = 1 ∧
    (∀ mu : Fin 4,
      HasDerivAt (fun s => quatSpinOrbit ω s mu)
        (QuaternionicE1GravityAndHorizonWalk.qmulR
          ![0, ω 0 / 2, ω 1 / 2, ω 2 / 2] (quatSpinOrbit ω t) mu) t) ∧
    QuaternionicE1GravityAndHorizonWalk.qmulR
      (QuaternionicE1GravityAndHorizonWalk.qmulR (quatSpinOrbit ω t)
        (QuaternionicE1GravityAndHorizonWalk.uQuatR S0))
      (QuaternionicE1GravityAndHorizonWalk.qconjR (quatSpinOrbit ω t)) =
      QuaternionicE1GravityAndHorizonWalk.uQuatR (gyroOrbit ω S0 t) := by
  by_cases hΩ : NewtonAndRedshift.rNorm3 ω = 0
  · have hω0 : ∀ i : Fin 3, ω i = 0 := by
      have hdot0 : Core.dot3R ω ω = 0 := by rw [← rNorm3_sq, hΩ, sq, zero_mul]
      unfold Core.dot3R at hdot0
      rw [Fin.sum_univ_three] at hdot0
      intro i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
    have hq_const : ∀ s : ℝ, quatSpinOrbit ω s = ![1, 0, 0, 0] := fun _ => by
      simp only [quatSpinOrbit, hΩ, ↓reduceIte]
    have hgyro0 : gyroOrbit ω S0 t = S0 := by
      simp only [gyroOrbit, hΩ, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hq_const t]
      simp [QuaternionicE1GravityAndHorizonWalk.qnormSqR,
        Matrix.cons_val_two, Matrix.cons_val_three]
    · intro mu
      have hqmul0 : QuaternionicE1GravityAndHorizonWalk.qmulR
          ![0, ω 0 / 2, ω 1 / 2, ω 2 / 2] (quatSpinOrbit ω t) mu = 0 := by
        rw [hq_const t]
        rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
          simp [QuaternionicE1GravityAndHorizonWalk.qmulR, hω0 0, hω0 1, hω0 2,
            Matrix.cons_val_two, Matrix.cons_val_three]
      rw [hqmul0]
      refine (hasDerivAt_const t ((![1, 0, 0, 0] : Fin 4 → ℝ) mu)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall ?_)
      intro s; dsimp only; rw [hq_const s]
    · rw [hq_const t, hgyro0]
      ext mu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
        simp [QuaternionicE1GravityAndHorizonWalk.qmulR,
          QuaternionicE1GravityAndHorizonWalk.qconjR,
          QuaternionicE1GravityAndHorizonWalk.uQuatR,
          Matrix.cons_val_two, Matrix.cons_val_three]
  · have hΩ_ne : NewtonAndRedshift.rNorm3 ω ≠ 0 := hΩ
    set Ω := NewtonAndRedshift.rNorm3 ω
    set n : Fin 3 → ℝ := fun i => ω i / Ω
    have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      have hdot : Core.dot3R ω ω = Ω ^ 2 := rNorm3_sq.symm
      unfold Core.dot3R at hdot
      rw [Fin.sum_univ_three] at hdot
      dsimp [n]
      field_simp [hΩ]; linear_combination hdot
    have hq_eq : ∀ s : ℝ, quatSpinOrbit ω s =
        ![Real.cos (Ω * s / 2), Real.sin (Ω * s / 2) * n 0,
          Real.sin (Ω * s / 2) * n 1, Real.sin (Ω * s / 2) * n 2] := fun s => by
      simp only [quatSpinOrbit, show NewtonAndRedshift.rNorm3 ω ≠ 0 from hΩ_ne, ↓reduceIte]
      rfl
    have hsc : Real.sin (Ω * t / 2) ^ 2 + Real.cos (Ω * t / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have hnorm : QuaternionicE1GravityAndHorizonWalk.qnormSqR (quatSpinOrbit ω t) = 1 := by
      rw [hq_eq t]
      unfold QuaternionicE1GravityAndHorizonWalk.qnormSqR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      calc Real.cos (Ω * t / 2) ^ 2 +
            (Real.sin (Ω * t / 2) * n 0) ^ 2 + (Real.sin (Ω * t / 2) * n 1) ^ 2 +
            (Real.sin (Ω * t / 2) * n 2) ^ 2
          = Real.cos (Ω * t / 2) ^ 2 + Real.sin (Ω * t / 2) ^ 2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by ring
        _ = 1 := by rw [hn_sq, mul_one]; linarith [hsc]
    have hode : ∀ mu : Fin 4,
        HasDerivAt (fun s => quatSpinOrbit ω s mu)
          (QuaternionicE1GravityAndHorizonWalk.qmulR
            ![0, ω 0 / 2, ω 1 / 2, ω 2 / 2] (quatSpinOrbit ω t) mu) t := by
      intro mu
      have hlin : HasDerivAt (fun s : ℝ => Ω * s / 2) (Ω / 2) t := by
        have h := ((hasDerivAt_id' t).const_mul Ω).div_const 2
        refine h.congr_deriv ?_; ring
      have hc : HasDerivAt (fun s => Real.cos (Ω * s / 2))
          (-Real.sin (Ω * t / 2) * (Ω / 2)) t := hlin.cos
      have hs : HasDerivAt (fun s => Real.sin (Ω * s / 2))
          (Real.cos (Ω * t / 2) * (Ω / 2)) t := hlin.sin
      have hωn : ∀ k : Fin 3, ω k = Ω * n k := fun k => by
        dsimp [n]; field_simp [hΩ]
      rw [hq_eq t]
      rcases fin4_cases mu with rfl | rfl | rfl | rfl
      · refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)).congr_deriv ?_
        · intro s; dsimp only; rw [hq_eq s]; rfl
        simp only [QuaternionicE1GravityAndHorizonWalk.qmulR,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [hωn 0, hωn 1, hωn 2]
        linear_combination (Ω / 2 * Real.sin (Ω * t / 2)) * hn_sq
      · refine ((hs.mul_const (n 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)).congr_deriv ?_
        · intro s; dsimp only; rw [hq_eq s]; rfl
        simp only [QuaternionicE1GravityAndHorizonWalk.qmulR,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [hωn 0, hωn 1, hωn 2]; ring
      · refine ((hs.mul_const (n 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)).congr_deriv ?_
        · intro s; dsimp only; rw [hq_eq s]; rfl
        simp only [QuaternionicE1GravityAndHorizonWalk.qmulR,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [hωn 0, hωn 1, hωn 2]; ring
      · refine ((hs.mul_const (n 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)).congr_deriv ?_
        · intro s; dsimp only; rw [hq_eq s]; rfl
        simp only [QuaternionicE1GravityAndHorizonWalk.qmulR,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [hωn 0, hωn 1, hωn 2]; ring
    have hadj : QuaternionicE1GravityAndHorizonWalk.qmulR
        (QuaternionicE1GravityAndHorizonWalk.qmulR (quatSpinOrbit ω t)
          (QuaternionicE1GravityAndHorizonWalk.uQuatR S0))
        (QuaternionicE1GravityAndHorizonWalk.qconjR (quatSpinOrbit ω t)) =
        QuaternionicE1GravityAndHorizonWalk.uQuatR (gyroOrbit ω S0 t) := by
      have hcos2 : Real.cos (Ω * t) =
          Real.cos (Ω * t / 2) ^ 2 - Real.sin (Ω * t / 2) ^ 2 := by
        have h := Real.cos_two_mul (Ω * t / 2)
        rw [show 2 * (Ω * t / 2) = Ω * t by ring] at h
        linarith [hsc]
      have hsin2 : Real.sin (Ω * t) =
          2 * Real.sin (Ω * t / 2) * Real.cos (Ω * t / 2) := by
        have h := Real.sin_two_mul (Ω * t / 2)
        rw [show 2 * (Ω * t / 2) = Ω * t by ring] at h
        exact h
      have h1mc : 1 - Real.cos (Ω * t) = 2 * Real.sin (Ω * t / 2) ^ 2 := by linarith [hcos2, hsc]
      have hgyro_eq : ∀ i, gyroOrbit ω S0 t i =
          Real.cos (Ω * t) * S0 i + Real.sin (Ω * t) * CoulombAndPeierls.cross3 n S0 i +
            (1 - Real.cos (Ω * t)) * Core.dot3R n S0 * n i := fun i => by
        simp only [gyroOrbit, show NewtonAndRedshift.rNorm3 ω ≠ 0 from hΩ_ne, ↓reduceIte]
        rfl
      have hnd : Core.dot3R n S0 = n 0 * S0 0 + n 1 * S0 1 + n 2 * S0 2 := by
        unfold Core.dot3R; rw [Fin.sum_univ_three]
      have hcr0 : CoulombAndPeierls.cross3 n S0 0 = n 1 * S0 2 - n 2 * S0 1 := rfl
      have hcr1 : CoulombAndPeierls.cross3 n S0 1 = n 2 * S0 0 - n 0 * S0 2 := rfl
      have hcr2 : CoulombAndPeierls.cross3 n S0 2 = n 0 * S0 1 - n 1 * S0 0 := rfl
      rw [hq_eq t]
      ext mu
      rcases fin4_cases mu with rfl | rfl | rfl | rfl
      · simp [QuaternionicE1GravityAndHorizonWalk.qmulR,
          QuaternionicE1GravityAndHorizonWalk.qconjR,
          QuaternionicE1GravityAndHorizonWalk.uQuatR]
        ring
      · simp only [QuaternionicE1GravityAndHorizonWalk.qmulR,
          QuaternionicE1GravityAndHorizonWalk.qconjR,
          QuaternionicE1GravityAndHorizonWalk.uQuatR,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [hgyro_eq 0, h1mc, hcos2, hsin2, hcr0, hnd]
        linear_combination -(Real.sin (Ω * t / 2) ^ 2 * S0 0) * hn_sq
      · simp only [QuaternionicE1GravityAndHorizonWalk.qmulR,
          QuaternionicE1GravityAndHorizonWalk.qconjR,
          QuaternionicE1GravityAndHorizonWalk.uQuatR,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [hgyro_eq 1, h1mc, hcos2, hsin2, hcr1, hnd]
        linear_combination -(Real.sin (Ω * t / 2) ^ 2 * S0 1) * hn_sq
      · simp only [QuaternionicE1GravityAndHorizonWalk.qmulR,
          QuaternionicE1GravityAndHorizonWalk.qconjR,
          QuaternionicE1GravityAndHorizonWalk.uQuatR,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        rw [hgyro_eq 2, h1mc, hcos2, hsin2, hcr2, hnd]
        linear_combination -(Real.sin (Ω * t / 2) ^ 2 * S0 2) * hn_sq
    exact ⟨hnorm, hode, hadj⟩

private lemma fccShiftsZ_moments_int :
    (∀ i : Fin 3, ∑ e : Fin 12, Core.fccShiftsZ e i = 0) ∧
    (∀ i j : Fin 3, ∑ e : Fin 12, Core.fccShiftsZ e i * Core.fccShiftsZ e j = if i = j then 8 else 0) ∧
    (∀ i j k : Fin 3, ∑ e : Fin 12, Core.fccShiftsZ e i * Core.fccShiftsZ e j * Core.fccShiftsZ e k = 0) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j k => ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private lemma fcc12_moments_and_curl_consistency :
    (∀ i : Fin 3, ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) = 0) ∧
    (∀ i j : Fin 3,
      (1 / 8 : ℝ) * ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e j : ℝ) =
        if i = j then 1 else 0) ∧
    (∀ i j k : Fin 3,
      ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e j : ℝ) *
        (Core.fccShiftsZ e k : ℝ) = 0) ∧
    (∀ (c : ℝ) (g : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (h : ℝ),
      h ≠ 0 →
      let f : (Fin 3 → ℝ) → ℝ := fun y =>
        c + ∑ m : Fin 3, g m * (y m - x m) +
          ∑ m : Fin 3, ∑ n : Fin 3, H m n * (y m - x m) * (y n - x n)
      ∀ i : Fin 3, gradFCC12 f h x i = g i) ∧
    (∀ (c : Fin 3 → ℝ) (dA : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (x : Fin 3 → ℝ) (h : ℝ),
      h ≠ 0 →
      let A : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y k =>
        c k + ∑ m : Fin 3, dA m k * (y m - x m) +
          ∑ m : Fin 3, ∑ n : Fin 3, H k m n * (y m - x m) * (y n - x n)
      ∀ i : Fin 3, curlFCC12 A h x i = curl3 dA i) := by
  have hm1 : ∀ i : Fin 3, ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) = 0 := fun i => by
    exact_mod_cast fccShiftsZ_moments_int.1 i
  have hm2_raw : ∀ i j : Fin 3,
      ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e j : ℝ) =
        if i = j then 8 else 0 := fun i j => by
    have h := fccShiftsZ_moments_int.2.1 i j
    have hc := congrArg (Int.cast : ℤ → ℝ) h
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, Int.cast_ofNat] at hc
      simpa [hij, Int.cast_sum, Int.cast_mul] using hc
    · simp only [hij, ↓reduceIte, Int.cast_zero] at hc
      simpa [hij, Int.cast_sum, Int.cast_mul] using hc
  have hm2 : ∀ i j : Fin 3,
      (1 / 8 : ℝ) * ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e j : ℝ) =
        if i = j then 1 else 0 := fun i j => by
    rw [hm2_raw i j]
    split_ifs <;> norm_num
  have hm3 : ∀ i j k : Fin 3,
      ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e j : ℝ) *
        (Core.fccShiftsZ e k : ℝ) = 0 := fun i j k => by
    exact_mod_cast fccShiftsZ_moments_int.2.2 i j k
  have hgrad : ∀ (c : ℝ) (g : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (h : ℝ),
      h ≠ 0 →
      let f : (Fin 3 → ℝ) → ℝ := fun y =>
        c + ∑ m : Fin 3, g m * (y m - x m) +
          ∑ m : Fin 3, ∑ n : Fin 3, H m n * (y m - x m) * (y n - x n)
      ∀ i : Fin 3, gradFCC12 f h x i = g i := by
    intro c g H x h hh f i
    unfold gradFCC12
    have hdiff : ∀ (e : Fin 12) (m : Fin 3),
        (x m + h * (Core.fccShiftsZ e m : ℝ)) - x m = h * (Core.fccShiftsZ e m : ℝ) := by
      intro e m; ring
    have hsum_e : ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * f (fun k => x k + h * (Core.fccShiftsZ e k : ℝ)) =
        c * (∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ)) +
        h * ∑ m : Fin 3, g m * (∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e m : ℝ)) +
        h ^ 2 * ∑ m : Fin 3, ∑ n : Fin 3, H m n *
          (∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e m : ℝ) *
            (Core.fccShiftsZ e n : ℝ)) := by
      simp only [f, hdiff, mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ =>
            Finset.sum_congr rfl fun e _ => by ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ =>
          Finset.sum_congr rfl fun e _ => by ring
    rw [hsum_e, hm1 i]
    simp_rw [hm2_raw i, hm3 i]
    simp only [mul_zero, zero_add, add_zero, Finset.sum_const_zero]
    have hsum_delta : ∑ m : Fin 3, g m * (if i = m then (8 : ℝ) else 0) = 8 * g i := by
      rw [Fin.sum_univ_three]
      rcases fin3_cases i with rfl | rfl | rfl <;> (simp; ring)
    rw [hsum_delta]
    field_simp [hh]
  have hcurl : ∀ (c : Fin 3 → ℝ) (dA : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
      (x : Fin 3 → ℝ) (h : ℝ),
      h ≠ 0 →
      let A : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y k =>
        c k + ∑ m : Fin 3, dA m k * (y m - x m) +
          ∑ m : Fin 3, ∑ n : Fin 3, H k m n * (y m - x m) * (y n - x n)
      ∀ i : Fin 3, curlFCC12 A h x i = curl3 dA i := by
    intro c dA H x h hh A i
    unfold curlFCC12
    have hcomp : ∀ j k : Fin 3, gradFCC12 (fun y => A y k) h x j = dA j k := fun j k =>
      hgrad (c k) (fun m => dA m k) (H k) x h hh j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [curl3, hcomp]
  exact ⟨hm1, hm2, hm3, hgrad, hcurl⟩

/-- **Headline Theorem 3 (`LenseThirring_4x4KoszulHarmonic_GyroscopeODE_And_QuaternionicE1`, `CRY-073`):**
Closes ALL Audit CS1 gaps on Lense-Thirring (`CRY-073`):
1. Public `HasDerivAt` from `g0_Kerr` to `dg0_Kerr` and from `dg0_Kerr` to `ddg0All_Kerr` (`27` second
   partials), proving Coulomb gauge `div g_0 = 0` and exact spatial harmonicity `Delta g_{0k} = 0`.
2. `4 x 4` weak-field metric `gLT4 = eta4 + hLT4` with `HasDerivAt` partials `dhLT4` and `dgammaLT4`,
   exact `koszul4 eta4 dhLT4 i.succ 0 j.succ = gammaLT G J x i j`, exact `koszul4 eta4 dhLT4 0 i.succ j.succ`,
   ALL `16` linearized vacuum Einstein equations `ricci4 0 dgammaLT4 = 0` / `einstein4 eta4 eta4 0 dgammaLT4 = 0`,
   and exact `O(a^3 / r^3)` (relative `O(a^2 / r^2)`) asymptotic agreement with `4 x 4` Kerr `gKerrY 0 3` along `d_phi`.
3. Dynamical `C^1` gyroscope precession ODE via `koszul4` (`S'(t) = omegaLT x S(t)`), exact spin-length
   conservation, explicit Rodrigues solution `gyroOrbit`, and `2 : 1` orbital Coriolis ratio `-curl3 dg0 = 2 omegaLT`.
4. Exact quaternionic `E_1` (`SU(2)`) spin-transport ODE `q'(t) = qmulR (0, omega/2) q(t)` (`qnormSqR q = 1`
   and exact `SO(3)` adjoint rotation matching `gyroOrbit`), `E_{12}` `3`-root shift link, and `FCC12`
   `1st`/`2nd`/`3rd` shift moments yielding `O(h^2)` discrete curl consistency (zero `O(h)` error on quadratics). -/
theorem LenseThirring_4x4KoszulHarmonic_GyroscopeODE_And_QuaternionicE1 :
    (∀ (G : ℝ) (J x : Fin 3 → ℝ), NewtonAndRedshift.rNorm3 x ≠ 0 →
      (∀ j k : Fin 3,
        HasDerivAt (fun s => g0_Kerr G J (Function.update x j (x j + s)) k)
          (dg0_Kerr G J x j k) 0) ∧
      (∀ j a b : Fin 3,
        HasDerivAt (fun s => dg0_Kerr G J (Function.update x j (x j + s)) a b)
          (ddg0All_Kerr G J x j a b) 0) ∧
      (∑ i : Fin 3, dg0_Kerr G J x i i = 0) ∧
      (∀ k : Fin 3, ∑ j : Fin 3, ddg0_Kerr G J x j k = 0) ∧
      (∀ (j : Fin 3) (mu nu : Fin 4),
        HasDerivAt (fun s => gLT4 G J (Function.update x j (x j + s)) mu nu)
          (dhLT4 G J x j.succ mu nu) 0) ∧
      (∀ (j : Fin 3) (lam mu nu : Fin 4),
        HasDerivAt (fun s => koszul4 SpecialRelativity.eta4
          (dhLT4 G J (Function.update x j (x j + s))) lam mu nu)
          (dgammaLT4 G J x j.succ lam mu nu) 0) ∧
      (∀ i j : Fin 3,
        koszul4 SpecialRelativity.eta4 (dhLT4 G J x) i.succ 0 j.succ = gammaLT G J x i j ∧
        koszul4 SpecialRelativity.eta4 (dhLT4 G J x) 0 i.succ j.succ =
          -(1 / 2 : ℝ) * (dg0_Kerr G J x i j + dg0_Kerr G J x j i)) ∧
      (∀ mu nu : Fin 4,
        ricci4 0 (dgammaLT4 G J x) mu nu = 0 ∧
        einstein4 SpecialRelativity.eta4 SpecialRelativity.eta4 0 (dgammaLT4 G J x) mu nu = 0)) ∧
    (∀ G M a r θ φ : ℝ, 0 < r →
      let x : Fin 3 → ℝ :=
        ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]
      let dphi : Fin 3 → ℝ :=
        ![-r * Real.sin θ * Real.sin φ, r * Real.sin θ * Real.cos φ, 0]
      Core.dot3R (g0_Kerr G ![0, 0, M * a] x) dphi = -2 * G * M * a * Real.sin θ ^ 2 / r ∧
      gKerrY G M a r (Real.cos θ) 0 3 - (-2 * G * M * a * Real.sin θ ^ 2 / r) =
        2 * G * M * a ^ 3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 / (r * (r ^ 2 + a ^ 2 * Real.cos θ ^ 2))) ∧
    (∀ (G : ℝ) (J x S0 : Fin 3 → ℝ) (S : ℝ → Fin 3 → ℝ),
      NewtonAndRedshift.rNorm3 x ≠ 0 →
      (∀ i : Fin 3, -curl3 (dg0_Kerr G J x) i = 2 * omegaLT G J x i) ∧
      ((∀ t : ℝ, ∀ i : Fin 3,
          HasDerivAt (fun s => S s i)
            (-∑ j : Fin 3, koszul4 SpecialRelativity.eta4 (dhLT4 G J x) i.succ 0 j.succ * S t j) t) ↔
        (∀ t : ℝ, ∀ i : Fin 3,
          HasDerivAt (fun s => S s i) (CoulombAndPeierls.cross3 (omegaLT G J x) (S t) i) t)) ∧
      ((∀ t : ℝ, ∀ i : Fin 3,
          HasDerivAt (fun s => S s i) (CoulombAndPeierls.cross3 (omegaLT G J x) (S t) i) t) →
        ∀ t : ℝ, HasDerivAt (fun s => Core.dot3R (S s) (S s)) 0 t ∧
          Core.dot3R (S t) (S t) = Core.dot3R (S 0) (S 0)) ∧
      (gyroOrbit (omegaLT G J x) S0 0 = S0 ∧
        (∀ t : ℝ, ∀ i : Fin 3,
          HasDerivAt (fun s => gyroOrbit (omegaLT G J x) S0 s i)
            (-∑ j : Fin 3, koszul4 SpecialRelativity.eta4 (dhLT4 G J x) i.succ 0 j.succ *
              gyroOrbit (omegaLT G J x) S0 t j) t) ∧
        (∀ t : ℝ, Core.dot3R (gyroOrbit (omegaLT G J x) S0 t) (gyroOrbit (omegaLT G J x) S0 t) =
          Core.dot3R S0 S0))) ∧
    (∀ (ω S0 : Fin 3 → ℝ) (t : ℝ),
      QuaternionicE1GravityAndHorizonWalk.qnormSqR (quatSpinOrbit ω t) = 1 ∧
      (∀ mu : Fin 4,
        HasDerivAt (fun s => quatSpinOrbit ω s mu)
          (QuaternionicE1GravityAndHorizonWalk.qmulR
            ![0, ω 0 / 2, ω 1 / 2, ω 2 / 2] (quatSpinOrbit ω t) mu) t) ∧
      QuaternionicE1GravityAndHorizonWalk.qmulR
        (QuaternionicE1GravityAndHorizonWalk.qmulR (quatSpinOrbit ω t)
          (QuaternionicE1GravityAndHorizonWalk.uQuatR S0))
        (QuaternionicE1GravityAndHorizonWalk.qconjR (quatSpinOrbit ω t)) =
        QuaternionicE1GravityAndHorizonWalk.uQuatR (gyroOrbit ω S0 t)) ∧
    ((E11E12ShiftAndDynamicalOrbifoldLeptogenesis.a3PosRoots6_E12.filter
        (fun v => decide (v 11 = 1))).length = 3 ∧
      (∀ i j : Fin 3,
        (1 / 8 : ℝ) * ∑ e : Fin 12, (Core.fccShiftsZ e i : ℝ) * (Core.fccShiftsZ e j : ℝ) =
          if i = j then 1 else 0) ∧
      (∀ (c : Fin 3 → ℝ) (dA : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
        (x : Fin 3 → ℝ) (h : ℝ),
        h ≠ 0 →
        let A : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y k =>
          c k + ∑ m : Fin 3, dA m k * (y m - x m) +
            ∑ m : Fin 3, ∑ n : Fin 3, H k m n * (y m - x m) * (y n - x n)
        ∀ i : Fin 3, curlFCC12 A h x i = curl3 dA i)) := by
  have hLT_old := ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G J x hx
    obtain ⟨hglt, hkosd, hkos, hlin⟩ := gLT4_koszul_and_linVacuum G J x hx
    exact ⟨fun j k => g0_Kerr_hasDerivAt G J x hx j k,
      fun j a b => dg0_Kerr_hasDerivAt G J x hx j a b,
      (hLT_old.2 G J x (fun _ => 0) hx).1,
      fun k => (dg0_Kerr_harmonic_and_div_grad G J x hx k).1,
      hglt, hkosd, hkos, hlin⟩
  · intro G M a r θ φ hr
    exact ⟨(kerr_weakfield_g0_match G M a r θ φ hr).2.1,
      (kerr_weakfield_g0_match G M a r θ φ hr).2.2⟩
  · intro G J x S0 S hx
    have hcor : ∀ i : Fin 3, -curl3 (dg0_Kerr G J x) i = 2 * omegaLT G J x i :=
      (hLT_old.2 G J x S0 hx).2.2.1
    have hkos_eq : ∀ (V : Fin 3 → ℝ) (i : Fin 3),
        (-∑ j : Fin 3, koszul4 SpecialRelativity.eta4 (dhLT4 G J x) i.succ 0 j.succ * V j) =
          CoulombAndPeierls.cross3 (omegaLT G J x) V i := by
      intro V i
      have hk := fun j => ((gLT4_koszul_and_linVacuum G J x hx).2.2.1 i j).1
      simp_rw [hk]
      exact (hLT_old.2 G J x V hx).2.2.2 i
    have hiff : (∀ t : ℝ, ∀ i : Fin 3,
          HasDerivAt (fun s => S s i)
            (-∑ j : Fin 3, koszul4 SpecialRelativity.eta4 (dhLT4 G J x) i.succ 0 j.succ * S t j) t) ↔
        (∀ t : ℝ, ∀ i : Fin 3,
          HasDerivAt (fun s => S s i) (CoulombAndPeierls.cross3 (omegaLT G J x) (S t) i) t) := by
      constructor <;> intro h t i <;>
        [ simpa only [hkos_eq (S t) i] using h t i;
          simpa only [← hkos_eq (S t) i] using h t i ]
    have hcons : (∀ t : ℝ, ∀ i : Fin 3,
          HasDerivAt (fun s => S s i) (CoulombAndPeierls.cross3 (omegaLT G J x) (S t) i) t) →
        ∀ t : ℝ, HasDerivAt (fun s => Core.dot3R (S s) (S s)) 0 t ∧
          Core.dot3R (S t) (S t) = Core.dot3R (S 0) (S 0) := by
      intro hS
      have hzero : ∀ s : ℝ, HasDerivAt (fun u => Core.dot3R (S u) (S u)) 0 s := by
        intro s
        have hp := hasDerivAt_dot3R_pair (hS s) (hS s)
        refine hp.congr_deriv ?_
        have horth : Core.dot3R (S s) (CoulombAndPeierls.cross3 (omegaLT G J x) (S s)) = 0 := by
          unfold Core.dot3R CoulombAndPeierls.cross3
          simp [Fin.sum_univ_three, Matrix.cons_val_two]; ring
        have hsym : Core.dot3R (CoulombAndPeierls.cross3 (omegaLT G J x) (S s)) (S s) =
            Core.dot3R (S s) (CoulombAndPeierls.cross3 (omegaLT G J x) (S s)) := by
          unfold Core.dot3R; simp [Fin.sum_univ_three]; ring
        rw [hsym, horth, add_zero]
      exact fun t => ⟨hzero t, const_all_of_hasDerivAt_zero hzero t 0⟩
    obtain ⟨hsol0, hsol_d, hsol_n⟩ := gyroOrbit_props (omegaLT G J x) S0
    refine ⟨hcor, hiff, hcons, hsol0, fun t i => ?_, hsol_n⟩
    simpa only [← hkos_eq (gyroOrbit (omegaLT G J x) S0 t) i] using hsol_d t i
  · intro ω S0 t
    exact quatSpinOrbit_props ω S0 t
  · exact ⟨hLT_old.1, fcc12_moments_and_curl_consistency.2.1, fcc12_moments_and_curl_consistency.2.2.2.2⟩

/-! ## §4. Master Bundle Theorem & Standard-Axiom Audits -/

/-- **Master Headline Theorem (`KerrVacuum_BirkhoffGauge_And_LenseThirring_master`):**
Bundles the complete Audit CS1 closures of all three classic-GR summits:
1. `Birkhoff_GeneralSphericalReduction_HasDerivAt_And_TimeGaugePullback` (`CRY-148`)
2. `Kerr_4x4VacuumEinstein_HorizonNullKilling_And_InducedArea` (`CRY-146`)
3. `LenseThirring_4x4KoszulHarmonic_GyroscopeODE_And_QuaternionicE1` (`CRY-073`). -/
theorem KerrVacuum_BirkhoffGauge_And_LenseThirring_master :
    (∀ (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr : ℝ → ℝ → ℝ)
      (t r θ _φ : ℝ), r ≠ 0 → Real.sin θ ≠ 0 →
      HasDerivAt (fun s => α s r) (α_t t r) t →
      HasDerivAt (fun s => α_t s r) (α_tt t r) t →
      HasDerivAt (fun s => α_r s r) (α_tr t r) t →
      HasDerivAt (fun s => β s r) (β_t t r) t →
      HasDerivAt (fun s => β_t s r) (β_tt t r) t →
      HasDerivAt (fun s => β_r s r) (β_tr t r) t →
      HasDerivAt (fun ρ => α t ρ) (α_r t r) r →
      HasDerivAt (fun ρ => α_t t ρ) (α_tr t r) r →
      HasDerivAt (fun ρ => α_r t ρ) (α_rr t r) r →
      HasDerivAt (fun ρ => β t ρ) (β_r t r) r →
      HasDerivAt (fun ρ => β_t t ρ) (β_tr t r) r →
      HasDerivAt (fun ρ => β_r t ρ) (β_rr t r) r →
      let e2a := Real.exp (2 * α t r)
      let e2b := Real.exp (2 * β t r)
      let dgam := dgammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
        (α_tt t r) (α_tr t r) (α_rr t r) (β_tt t r) (β_tr t r) (β_rr t r) r θ
      ∀ lam mu nu : Fin 4,
        HasDerivAt
          (fun s => gammaSphTD4 (Real.exp (2 * α s r)) (Real.exp (2 * β s r))
            (α_t s r) (α_r s r) (β_t s r) (β_r s r) r θ lam mu nu) (dgam 0 lam mu nu) t ∧
        HasDerivAt
          (fun ρ => gammaSphTD4 (Real.exp (2 * α t ρ)) (Real.exp (2 * β t ρ))
            (α_t t ρ) (α_r t ρ) (β_t t ρ) (β_r t ρ) ρ θ lam mu nu) (dgam 1 lam mu nu) r) ∧
    (∀ A B C r θ : ℝ, A ≠ 0 → A < 0 → A * C - B ^ 2 < 0 →
      (jacDiagSph A B).det = 1 ∧ 0 < -A ∧ 0 < C - B ^ 2 / A ∧
      (jacDiagSph A B)ᵀ * gSphGen4 A B C r θ * jacDiagSph A B =
        gSphTD4 (Real.exp (2 * ((1 / 2 : ℝ) * Real.log (-A))))
          (Real.exp (2 * ((1 / 2 : ℝ) * Real.log (C - B ^ 2 / A)))) r θ) ∧
    (∀ G M a r y : ℝ, sigmaKerrY a r y ≠ 0 → deltaKerr G M a r ≠ 0 → s2Kerr y ≠ 0 →
      gKerrY G M a r y * gKerrYInv G M a r y = 1 ∧
      (gKerrY G M a r y).det = -(sigmaKerrY a r y) ^ 2 ∧
      (∀ lam mu nu : Fin 4,
        koszul4 (gKerrYInv G M a r y) (dgKerrY G M a r y) lam mu nu = gammaKerrY G M a r y lam mu nu) ∧
      (∀ mu nu : Fin 4,
        einstein4 (gKerrY G M a r y) (gKerrYInv G M a r y)
          (gammaKerrY G M a r y) (dgammaKerrY G M a r y) mu nu = 0)) ∧
    (∀ G M a : ℝ, 0 < G → 0 < M → a ^ 2 ≤ G ^ 2 * M ^ 2 →
      let rp := rKerrPlus G M a
      (∀ y : ℝ, xiKerr G M a ⬝ᵥ (gKerrY G M a rp y *ᵥ xiKerr G M a) = 0) ∧
      (2 * Real.pi * ∫ y in (-1 : ℝ)..1, Real.sqrt (gKerrY G M a rp y 2 2 * gKerrY G M a rp y 3 3) =
        areaKerr G M a) ∧
      M = 2 * tempHKerr G M a * entropyKerr G M a + 2 * omegaHKerr G M a * (M * a)) ∧
    (∀ (G : ℝ) (J x S0 : Fin 3 → ℝ), NewtonAndRedshift.rNorm3 x ≠ 0 →
      (∀ mu nu : Fin 4,
        einstein4 SpecialRelativity.eta4 SpecialRelativity.eta4 0 (dgammaLT4 G J x) mu nu = 0) ∧
      (gyroOrbit (omegaLT G J x) S0 0 = S0 ∧
        (∀ t : ℝ, ∀ i : Fin 3,
          HasDerivAt (fun s => gyroOrbit (omegaLT G J x) S0 s i)
            (-∑ j : Fin 3, koszul4 SpecialRelativity.eta4 (dhLT4 G J x) i.succ 0 j.succ *
              gyroOrbit (omegaLT G J x) S0 t j) t)) ∧
      (∀ t : ℝ,
        QuaternionicE1GravityAndHorizonWalk.qnormSqR (quatSpinOrbit (omegaLT G J x) t) = 1 ∧
        QuaternionicE1GravityAndHorizonWalk.qmulR
          (QuaternionicE1GravityAndHorizonWalk.qmulR (quatSpinOrbit (omegaLT G J x) t)
            (QuaternionicE1GravityAndHorizonWalk.uQuatR S0))
          (QuaternionicE1GravityAndHorizonWalk.qconjR (quatSpinOrbit (omegaLT G J x) t)) =
          QuaternionicE1GravityAndHorizonWalk.uQuatR (gyroOrbit (omegaLT G J x) S0 t))) := by
  have hB := Birkhoff_GeneralSphericalReduction_HasDerivAt_And_TimeGaugePullback
  have hK := Kerr_4x4VacuumEinstein_HorizonNullKilling_And_InducedArea
  have hL := LenseThirring_4x4KoszulHarmonic_GyroscopeODE_And_QuaternionicE1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr t r θ φ hr hs
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ _ _ lam mu nu
    obtain ⟨_, hch2⟩ := hB.1 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr t r θ φ hr hs
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    have hch := hch2 lam mu nu
    exact ⟨hch.1, hch.2.1⟩
  · intro A B C r θ hA hAn hlor
    obtain ⟨hdet, _, hsig⟩ := hB.2.2.1 A B C r θ hA
    obtain ⟨hp1, hp2, heq⟩ := hsig hAn hlor
    exact ⟨hdet, hp1, hp2, heq⟩
  · intro G M a r y hS hDe hs
    obtain ⟨hinv, hdet, _, hkos, _, _, _, hE⟩ := hK.1 G M a r y 0 0 hS hDe hs
    exact ⟨hinv, hdet, hkos, hE⟩
  · intro G M a hG hM ha
    obtain ⟨_, _, _, _, hnull, _, harea, _, _, hsm, _, _⟩ := hK.2 G M a hG hM ha
    exact ⟨hnull, harea, hsm⟩
  · intro G J x S0 hx
    obtain ⟨_, _, _, _, _, _, _, hlin⟩ := hL.1 G J x hx
    obtain ⟨_, _, _, hsol0, hsol_d, _⟩ := hL.2.2.1 G J x S0 (fun _ => 0) hx
    exact ⟨fun mu nu => (hlin mu nu).2, ⟨hsol0, hsol_d⟩, fun t =>
      ⟨(hL.2.2.2.1 (omegaLT G J x) S0 t).1, (hL.2.2.2.1 (omegaLT G J x) S0 t).2.2⟩⟩

#print axioms Birkhoff_GeneralSphericalReduction_HasDerivAt_And_TimeGaugePullback
#print axioms Kerr_4x4VacuumEinstein_HorizonNullKilling_And_InducedArea
#print axioms LenseThirring_4x4KoszulHarmonic_GyroscopeODE_And_QuaternionicE1
#print axioms KerrVacuum_BirkhoffGauge_And_LenseThirring_master

end Reached.KerrVacuumBirkhoffGaugeAndLenseThirring

