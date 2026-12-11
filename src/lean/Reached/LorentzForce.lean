import Mathlib
import Physics.SpaceTime.Core
import Reached.CoulombAndPeierls
import Reached.DiscreteMaxwellFCC
import Reached.PathIntegralAndAharonovBohm
import Reached.QuantumMotionAndTunnelling
import Physics.Particles.StandardModelBase

/-!
# The Lorentz Force (`CRY-107` / `MAT-032`): `FCC12` Peierls Magnetic Flux Commutator, Electric Field, and `6D` Symplectic Boris Pusher

**Records:** CRY-107, CRY-439
**Shows:**
- Proves the main results (phase12_zero3, phase12_add3, phase12_neg3, phase12_int_cast3, phase12 norm3, fccShiftsZ_cast3, fccShiftsZ_opp3, fccShifts12_opp3) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/LorentzForce] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the bottom-up.
**Rests on:** none (mathematics only)
-/

namespace Reached.LorentzForce

open Matrix BigOperators
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.Core
open Reached.CoulombAndPeierls
open Reached.DiscreteMaxwellFCC
open Reached.PathIntegralAndAharonovBohm
open Reached.QuantumMotionAndTunnelling
open Physics.Particles.StandardModelBase

/-! ## §3a `FCC12` Uniform Magnetic Peierls Connection, Velocity Operators, and Electric-Magnetic Commutators (`CRY-107`) -/

/-- Periodic Landau-gauge `U(1)` Peierls connection `U_magB m` on `FCC12` (`m : ZMod 12` flux quanta). -/
noncomputable def U_magB (m : ZMod 12) (x : FCC12) (e : Fin 12) : ℂ :=
  phase12 (m * fccShifts12 e 0 * (2 * x.1 1 + fccShifts12 e 1))

/-- Exact signed `xy`-projected parallelogram area `s2_x s1_y - s1_x s2_y` on `FCC12`. -/
def triAreaZ (e1 e2 : Fin 12) : ℤ :=
  fccShiftsZ e2 0 * fccShiftsZ e1 1 - fccShiftsZ e1 0 * fccShiftsZ e2 1

/-- Symmetric midpoint link phase for a `2`-step hop `(e1, e2)` under `U_magB m`. -/
noncomputable def avgLinkPhase (m : ZMod 12) (x : FCC12) (e1 e2 : Fin 12) : ℂ :=
  phase12 (m * (fccShifts12 e1 0 + fccShifts12 e2 0) * (2 * x.1 1 + fccShifts12 e1 1 + fccShifts12 e2 1))

/-- Gauge-covariant `x`-velocity operator `V_x(U) = (-i/2) ∑_e s_{e,x} T_cov(U, e)` on `FCC12`. -/
noncomputable def V_x_FCC (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  (-Complex.I / 2) * ∑ e : Fin 12, (fccShiftsZ e 0 : ℂ) * covShift U e ψ x

/-- Gauge-covariant `y`-velocity operator `V_y(U) = (-i/2) ∑_e s_{e,y} T_cov(U, e)` on `FCC12`. -/
noncomputable def V_y_FCC (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  (-Complex.I / 2) * ∑ e : Fin 12, (fccShiftsZ e 1 : ℂ) * covShift U e ψ x

/-- Pure `yz`-plane `y`-velocity `V_{y,yz}(U)` over shifts `{4, 5, 10, 11}`. -/
noncomputable def V_y_yz_FCC (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  (-Complex.I / 2) * ∑ e : Fin 12,
    (if e = 4 ∨ e = 5 ∨ e = 10 ∨ e = 11 then (fccShiftsZ e 1 : ℂ) * covShift U e ψ x else 0)

/-- Covariant `x`-direction kinetic inverse-mass operator `K_x(U) = (1/2) ∑_e s_{e,x}^2 T_cov(U, e)`. -/
noncomputable def K_x_FCC (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  (1 / 2 : ℂ) * ∑ e : Fin 12, ((fccShiftsZ e 0 ^ 2 : ℤ) : ℂ) * covShift U e ψ x

/-- Static `x`-direction electric potential `V_elec E0` on `FCC12` (`-(E0 * x_0) ψ(x)`). -/
noncomputable def V_elec_FCC (E0 : ℝ) (ψ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  -((E0 * (x.1 0).val : ℝ) : ℂ) * ψ x

/-- Globally periodic time-dependent electromagnetic Peierls link `exp(i q E_x t s_{e,x}) * U_magB m`. -/
noncomputable def U_EB (m : ZMod 12) (q E_x t : ℝ) (x : FCC12) (e : Fin 12) : ℂ :=
  Complex.exp (((q * E_x * t * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I) * U_magB m x e

/-- Decidable check whether `(e1, e2)` sums to an elementary `FCC12` shift (forms a triangle). -/
def isTriPairBool (e1 e2 : Fin 12) : Bool :=
  (List.finRange 12).any fun e3 =>
    decide (fccShiftsZ e1 0 + fccShiftsZ e2 0 = fccShiftsZ e3 0 ∧
            fccShiftsZ e1 1 + fccShiftsZ e2 1 = fccShiftsZ e3 1 ∧
            fccShiftsZ e1 2 + fccShiftsZ e2 2 = fccShiftsZ e3 2)

/-- Exact `2`-hop Peierls magnetic curvature operator in `(-i) [covHop(U_magB m), V_x(U_magB m)]`. -/
noncomputable def peierlsCurv2Hop_x (m : ZMod 12) (ψ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  ∑ e1 : Fin 12, ∑ e2 : Fin 12,
    if isTriPairBool e1 e2 then 0 else
      (-((fccShiftsZ e2 0 : ℂ) * Complex.I *
        Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12))) *
        avgLinkPhase m x e1 e2 * ψ (x + fccShiftVec e1 + fccShiftVec e2)

private lemma phase12_zero3 : phase12 0 = 1 := by
  simp [phase12]

private lemma phase12_add3 (a b : ZMod 12) : phase12 (a + b) = phase12 a * phase12 b := by
  unfold phase12
  rw [← Complex.exp_add]
  have hz : (a + b).val = (a.val + b.val) % 12 := ZMod.val_add a b
  have hmod : ∃ q : ℕ, a.val + b.val = 12 * q + (a + b).val :=
    ⟨(a.val + b.val) / 12, by rw [hz]; exact (Nat.div_add_mod _ _).symm⟩
  rcases hmod with ⟨q, hq⟩
  have hdiff : ((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I =
      (((2 * Real.pi * (a.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I +
       ((2 * Real.pi * (b.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) -
      (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hqr : (a.val : ℝ) + (b.val : ℝ) = 12 * (q : ℝ) + ((a + b).val : ℝ) := by exact_mod_cast hq
    push_cast
    rw [show (((a + b).val : ℂ)) = (a.val : ℂ) + (b.val : ℂ) - 12 * (q : ℂ) by
      have : ((a.val : ℂ) + (b.val : ℂ)) = 12 * (q : ℂ) + ((a + b).val : ℂ) := by exact_mod_cast hqr
      linear_combination -this]
    ring
  rw [hdiff, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

private lemma phase12_neg3 (a : ZMod 12) : phase12 (-a) = star (phase12 a) := by
  have h0 : phase12 (-a) * phase12 a = 1 := by
    rw [← phase12_add3, neg_add_cancel, phase12_zero3]
  have hn : ‖phase12 a‖ = 1 := by
    unfold phase12; exact Complex.norm_exp_ofReal_mul_I _
  have hst : star (phase12 a) * phase12 a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
    norm_num
  exact mul_right_cancel₀ (by unfold phase12; exact Complex.exp_ne_zero _) (h0.trans hst.symm)

private lemma phase12_int_cast3 (k : ℤ) :
    phase12 (k : ZMod 12) = Complex.exp (((2 * Real.pi * (k : ℝ) / 12 : ℝ) : ℂ) * Complex.I) := by
  unfold phase12
  have hmod : ∃ q : ℤ, k = 12 * q + (((k : ZMod 12).val : ℤ)) := by
    refine ⟨k / 12, ?_⟩
    have hv : ((k : ZMod 12).val : ℤ) = k % 12 := ZMod.val_intCast k
    rw [hv]; omega
  rcases hmod with ⟨q, hq⟩
  have hdiff : ((2 * Real.pi * ((k : ZMod 12).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (k : ℝ) / 12 : ℝ) : ℂ) * Complex.I -
      (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hqr : (k : ℝ) = 12 * (q : ℝ) + ((k : ZMod 12).val : ℝ) := by exact_mod_cast hq
    push_cast
    rw [show (((k : ZMod 12).val : ℂ)) = (k : ℂ) - 12 * (q : ℂ) by
      have : (k : ℂ) = 12 * (q : ℂ) + ((k : ZMod 12).val : ℂ) := by exact_mod_cast hqr
      linear_combination -this]
    ring
  rw [hdiff, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma phase12_norm3 (a : ZMod 12) : ‖phase12 a‖ = 1 := by
  unfold phase12; exact Complex.norm_exp_ofReal_mul_I _

private lemma fccShiftsZ_cast3 (e : Fin 12) (i : Fin 3) :
    (fccShiftsZ e i : ZMod 12) = fccShifts12 e i := by
  fin_cases e <;> fin_cases i <;> decide

private lemma fccShiftsZ_opp3 (e : Fin 12) (i : Fin 3) :
    fccShiftsZ (fccOpp12 e) i = -fccShiftsZ e i := by
  fin_cases e <;> fin_cases i <;> decide

private lemma fccShifts12_opp3 (e : Fin 12) (i : Fin 3) :
    fccShifts12 (fccOpp12 e) i = -fccShifts12 e i := by
  fin_cases e <;> fin_cases i <;> decide

private lemma fccOpp12_invol3 (e : Fin 12) : fccOpp12 (fccOpp12 e) = e := by
  fin_cases e <;> rfl

private lemma fccShiftVec_opp3 (e : Fin 12) : fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i; fin_cases e <;> fin_cases i <;> decide

private lemma fcc_sum_addRight3 {R : Type*} [AddCommMonoid R] (s : FCC12) (f : FCC12 → R) :
    (∑ x : FCC12, f (x + s)) = ∑ x : FCC12, f x :=
  Fintype.sum_equiv (Equiv.addRight s) (fun x => f (x + s)) f (fun _ => rfl)

private lemma U_magB_isU1Conn (m : ZMod 12) : IsU1Conn (U_magB m) := by
  refine ⟨fun x e => ?_, fun x e => ?_⟩
  · unfold U_magB; exact phase12_norm3 _
  · unfold U_magB
    rw [← phase12_neg3]
    congr 1
    simp only [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec, fccShifts12_opp3]
    ring

private lemma U_magB_triHol (m : ZMod 12) (x : FCC12) (e1 e2 e3 : Fin 12)
    (h : IsFccTri e1 e2 e3) :
    triHol (U_magB m) x e1 e2 e3 = phase12 (m * (triAreaZ e1 e2 : ZMod 12)) := by
  have hs : ∀ i : Fin 3, fccShifts12 e3 i = -(fccShifts12 e1 i + fccShifts12 e2 i) := by
    intro i
    have h0 : fccShifts12 e1 i + fccShifts12 e2 i + fccShifts12 e3 i = 0 := by
      have := congrFun (congrArg Subtype.val h) i
      simpa [fccShiftVec] using this
    linear_combination h0
  unfold triHol U_magB
  rw [← phase12_add3, ← phase12_add3]
  congr 1
  simp only [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec, hs 0, hs 1]
  unfold triAreaZ
  push_cast
  rw [fccShiftsZ_cast3, fccShiftsZ_cast3, fccShiftsZ_cast3, fccShiftsZ_cast3]
  ring

private lemma covShift_U_magB_comm (m : ZMod 12) (e1 e2 : Fin 12) (ψ : FCC12 → ℂ) (x : FCC12) :
    covShift (U_magB m) e1 (covShift (U_magB m) e2 ψ) x -
      covShift (U_magB m) e2 (covShift (U_magB m) e1 ψ) x =
      (2 * Complex.I * Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12)) *
        avgLinkPhase m x e1 e2 * ψ (x + fccShiftVec e1 + fccShiftVec e2) := by
  have h12 : U_magB m x e1 * U_magB m (x + fccShiftVec e1) e2 =
      avgLinkPhase m x e1 e2 * phase12 (m * (triAreaZ e1 e2 : ZMod 12)) := by
    unfold U_magB avgLinkPhase triAreaZ
    rw [← phase12_add3, ← phase12_add3]
    congr 1
    simp only [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec]
    push_cast
    rw [fccShiftsZ_cast3, fccShiftsZ_cast3, fccShiftsZ_cast3, fccShiftsZ_cast3]
    ring
  have h21 : U_magB m x e2 * U_magB m (x + fccShiftVec e2) e1 =
      avgLinkPhase m x e1 e2 * phase12 (-(m * (triAreaZ e1 e2 : ZMod 12))) := by
    unfold U_magB avgLinkPhase triAreaZ
    rw [← phase12_add3, ← phase12_add3]
    congr 1
    simp only [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec]
    push_cast
    rw [fccShiftsZ_cast3, fccShiftsZ_cast3, fccShiftsZ_cast3, fccShiftsZ_cast3]
    ring
  have hsin : phase12 (m * (triAreaZ e1 e2 : ZMod 12)) -
      phase12 (-(m * (triAreaZ e1 e2 : ZMod 12))) =
      2 * Complex.I * Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12) := by
    have hm : m * (triAreaZ e1 e2 : ZMod 12) = (((m.val : ℤ) * triAreaZ e1 e2 : ℤ) : ZMod 12) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hm, ← Int.cast_neg, phase12_int_cast3, phase12_int_cast3]
    have he1 : ((2 * Real.pi * (((m.val : ℤ) * triAreaZ e1 e2 : ℤ) : ℝ) / 12 : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12 : ℝ) : ℂ) * Complex.I := by
      push_cast; rfl
    have he2 : ((2 * Real.pi * ((-((m.val : ℤ) * triAreaZ e1 e2) : ℤ) : ℝ) / 12 : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [he1, he2]
    set θ : ℝ := 2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, sub_self,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  simp only [covShift]
  rw [add_assoc x (fccShiftVec e2) (fccShiftVec e1), add_comm (fccShiftVec e2) (fccShiftVec e1),
    ← add_assoc, ← mul_assoc, ← mul_assoc, h12, h21]
  calc avgLinkPhase m x e1 e2 * phase12 (m * (triAreaZ e1 e2 : ZMod 12)) *
          ψ (x + fccShiftVec e1 + fccShiftVec e2) -
        avgLinkPhase m x e1 e2 * phase12 (-(m * (triAreaZ e1 e2 : ZMod 12))) *
          ψ (x + fccShiftVec e1 + fccShiftVec e2)
      = (phase12 (m * (triAreaZ e1 e2 : ZMod 12)) -
          phase12 (-(m * (triAreaZ e1 e2 : ZMod 12)))) *
          avgLinkPhase m x e1 e2 * ψ (x + fccShiftVec e1 + fccShiftVec e2) := by ring
    _ = _ := by rw [hsin]

private lemma covHop_Vx_comm_U_magB (m : ZMod 12) (ψ : FCC12 → ℂ) (x : FCC12) :
    (-Complex.I) * (covHop (U_magB m) (V_x_FCC (U_magB m) ψ) x -
        V_x_FCC (U_magB m) (covHop (U_magB m) ψ) x) =
      Real.sin (2 * Real.pi * (m.val : ℝ) / 12) *
        (4 * V_y_FCC (U_magB m) ψ x + 4 * V_y_yz_FCC (U_magB m) ψ x) +
      peierlsCurv2Hop_x m ψ x := by
  have hcov_eq : ∀ φ y, covHop (U_magB m) φ y = ∑ e1 : Fin 12, covShift (U_magB m) e1 φ y := by
    intro φ y; rfl
  have hVx_eq : ∀ φ y, V_x_FCC (U_magB m) φ y =
      (-Complex.I / 2) * ∑ e2 : Fin 12, (fccShiftsZ e2 0 : ℂ) * covShift (U_magB m) e2 φ y := by
    intro φ y; rfl
  have hshift_sum : ∀ e1 : Fin 12,
      covShift (U_magB m) e1 (V_x_FCC (U_magB m) ψ) x =
      (-Complex.I / 2) * ∑ e2 : Fin 12, (fccShiftsZ e2 0 : ℂ) *
        covShift (U_magB m) e1 (covShift (U_magB m) e2 ψ) x := by
    intro e1
    simp only [covShift, V_x_FCC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e2 _ => by ring
  have hdouble : (-Complex.I) * (covHop (U_magB m) (V_x_FCC (U_magB m) ψ) x -
      V_x_FCC (U_magB m) (covHop (U_magB m) ψ) x) =
      ∑ e1 : Fin 12, ∑ e2 : Fin 12,
        (-((fccShiftsZ e2 0 : ℂ) * Complex.I *
          Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12))) *
          avgLinkPhase m x e1 e2 * ψ (x + fccShiftVec e1 + fccShiftVec e2) := by
    rw [hcov_eq, hVx_eq]
    simp_rw [hshift_sum]
    have hcov_fn : covHop (U_magB m) ψ = fun y => ∑ e1 : Fin 12, covShift (U_magB m) e1 ψ y :=
      funext fun y => hcov_eq ψ y
    rw [hcov_fn]
    have hV_swap : ∑ e2 : Fin 12, (fccShiftsZ e2 0 : ℂ) *
          covShift (U_magB m) e2 (fun y => ∑ e1 : Fin 12, covShift (U_magB m) e1 ψ y) x =
        ∑ e1 : Fin 12, ∑ e2 : Fin 12, (fccShiftsZ e2 0 : ℂ) *
          covShift (U_magB m) e2 (covShift (U_magB m) e1 ψ) x := by
      have hcov2 : ∀ e2 : Fin 12,
          covShift (U_magB m) e2 (fun y => ∑ e1 : Fin 12, covShift (U_magB m) e1 ψ y) x =
          ∑ e1 : Fin 12, covShift (U_magB m) e2 (covShift (U_magB m) e1 ψ) x := by
        intro e2; simp [covShift, Finset.mul_sum]
      simp_rw [hcov2, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hV_swap, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc]
    have hcoeff_simp : (-Complex.I) * (-Complex.I / 2) = -(1 / 2 : ℂ) := by
      calc (-Complex.I) * (-Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
        _ = (-1) / 2 := by rw [Complex.I_mul_I]
        _ = -(1 / 2 : ℂ) := by ring
    rw [hcoeff_simp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e2 _ => ?_
    have hc := covShift_U_magB_comm m e1 e2 ψ x
    calc -(1 / 2 : ℂ) * ((fccShiftsZ e2 0 : ℂ) * covShift (U_magB m) e1 (covShift (U_magB m) e2 ψ) x -
            (fccShiftsZ e2 0 : ℂ) * covShift (U_magB m) e2 (covShift (U_magB m) e1 ψ) x)
        = -(1 / 2 : ℂ) * (fccShiftsZ e2 0 : ℂ) *
            (covShift (U_magB m) e1 (covShift (U_magB m) e2 ψ) x -
             covShift (U_magB m) e2 (covShift (U_magB m) e1 ψ) x) := by ring
      _ = -(1 / 2 : ℂ) * (fccShiftsZ e2 0 : ℂ) *
            ((2 * Complex.I * Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12)) *
              avgLinkPhase m x e1 e2 * ψ (x + fccShiftVec e1 + fccShiftVec e2)) := by rw [hc]
      _ = _ := by ring
  rw [hdouble]
  -- Split each (e1, e2) term into isTriPairBool = true vs false!
  have hsplit : (∑ e1 : Fin 12, ∑ e2 : Fin 12,
      (-((fccShiftsZ e2 0 : ℂ) * Complex.I *
        Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12))) *
        avgLinkPhase m x e1 e2 * ψ (x + fccShiftVec e1 + fccShiftVec e2)) =
      (∑ e1 : Fin 12, ∑ e2 : Fin 12,
        if isTriPairBool e1 e2 then
          (-((fccShiftsZ e2 0 : ℂ) * Complex.I *
            Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12))) *
            avgLinkPhase m x e1 e2 * ψ (x + fccShiftVec e1 + fccShiftVec e2)
        else 0) + peierlsCurv2Hop_x m ψ x := by
    unfold peierlsCurv2Hop_x
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e2 _ => by
      by_cases h : isTriPairBool e1 e2 = true <;> simp [h]
  rw [hsplit]
  congr 1
  -- For isTriPairBool e1 e2 = true, re-index by e_out : Fin 12 and close integer weights by decide +kernel!
  let triOut (e1 e2 : Fin 12) : Fin 12 :=
    (List.finRange 12).find? (fun e3 =>
      decide (fccShiftsZ e1 0 + fccShiftsZ e2 0 = fccShiftsZ e3 0 ∧
              fccShiftsZ e1 1 + fccShiftsZ e2 1 = fccShiftsZ e3 1 ∧
              fccShiftsZ e1 2 + fccShiftsZ e2 2 = fccShiftsZ e3 2)) |>.getD 0
  have htri_props : ∀ e1 e2 : Fin 12, isTriPairBool e1 e2 = true →
      (fccShiftsZ e1 0 + fccShiftsZ e2 0 = fccShiftsZ (triOut e1 e2) 0 ∧
       fccShiftsZ e1 1 + fccShiftsZ e2 1 = fccShiftsZ (triOut e1 e2) 1 ∧
       fccShiftsZ e1 2 + fccShiftsZ e2 2 = fccShiftsZ (triOut e1 e2) 2) ∧
      (triAreaZ e1 e2 = 1 ∨ triAreaZ e1 e2 = -1 ∨ triAreaZ e1 e2 = 0) := by
    decide +kernel
  have hterm_tri : ∀ e1 e2 : Fin 12,
      (if isTriPairBool e1 e2 then
        (-((fccShiftsZ e2 0 : ℂ) * Complex.I *
          Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12))) *
          avgLinkPhase m x e1 e2 * ψ (x + fccShiftVec e1 + fccShiftVec e2)
      else 0) =
      ∑ e_out : Fin 12,
        if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then
          (-Complex.I * Real.sin (2 * Real.pi * (m.val : ℝ) / 12)) *
            ((fccShiftsZ e2 0 * triAreaZ e1 e2 : ℤ) : ℂ) * covShift (U_magB m) e_out ψ x
        else 0 := by
    intro e1 e2
    by_cases htp : isTriPairBool e1 e2 = true
    · simp only [htp, ↓reduceIte, true_and]
      rw [Finset.sum_eq_single (triOut e1 e2)]
      · simp only [↓reduceIte]
        obtain ⟨hs, harea⟩ := htri_props e1 e2 htp
        have hshift_vec : x + fccShiftVec e1 + fccShiftVec e2 = x + fccShiftVec (triOut e1 e2) := by
          ext i
          simp only [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec]
          rw [add_assoc]
          congr 1
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
          rcases hi3 with rfl | rfl | rfl
          · rw [← fccShiftsZ_cast3, ← fccShiftsZ_cast3, ← fccShiftsZ_cast3, ← Int.cast_add, hs.1]
          · rw [← fccShiftsZ_cast3, ← fccShiftsZ_cast3, ← fccShiftsZ_cast3, ← Int.cast_add, hs.2.1]
          · rw [← fccShiftsZ_cast3, ← fccShiftsZ_cast3, ← fccShiftsZ_cast3, ← Int.cast_add, hs.2.2]
        have havg : avgLinkPhase m x e1 e2 = U_magB m x (triOut e1 e2) := by
          unfold avgLinkPhase U_magB
          congr 1
          rw [add_assoc (2 * x.1 1)]
          simp only [← fccShiftsZ_cast3, ← Int.cast_add, hs.1, hs.2.1]
        have hsin_area : Real.sin (2 * Real.pi * ((m.val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12) =
            (triAreaZ e1 e2 : ℝ) * Real.sin (2 * Real.pi * (m.val : ℝ) / 12) := by
          rcases harea with ha | ha | ha <;> rw [ha]
          · simp
          · rw [show (2 * Real.pi * ((m.val : ℝ) * ((-1 : ℤ) : ℝ)) / 12) =
              -(2 * Real.pi * (m.val : ℝ) / 12) by push_cast; ring, Real.sin_neg]
            push_cast; ring
          · simp
        rw [hshift_vec, havg, hsin_area]
        unfold covShift
        push_cast; ring
      · intro e' _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [htp]
  simp_rw [hterm_tri]
  have hreord : (∑ e1 : Fin 12, ∑ e2 : Fin 12, ∑ e_out : Fin 12,
      if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then
        (-Complex.I * Real.sin (2 * Real.pi * (m.val : ℝ) / 12)) *
          ((fccShiftsZ e2 0 * triAreaZ e1 e2 : ℤ) : ℂ) * covShift (U_magB m) e_out ψ x
      else 0) =
      ∑ e_out : Fin 12, ∑ e1 : Fin 12, ∑ e2 : Fin 12,
        if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then
          (-Complex.I * Real.sin (2 * Real.pi * (m.val : ℝ) / 12)) *
            ((fccShiftsZ e2 0 * triAreaZ e1 e2 : ℤ) : ℂ) * covShift (U_magB m) e_out ψ x
        else 0 := by
    calc _ = ∑ e1 : Fin 12, ∑ e_out : Fin 12, ∑ e2 : Fin 12,
              if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then
                (-Complex.I * Real.sin (2 * Real.pi * (m.val : ℝ) / 12)) *
                  ((fccShiftsZ e2 0 * triAreaZ e1 e2 : ℤ) : ℂ) * covShift (U_magB m) e_out ψ x
              else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hreord]
  have hsum_comm2 : ∀ e_out : Fin 12,
      (∑ e1 : Fin 12, ∑ e2 : Fin 12,
        if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then
          (-Complex.I * Real.sin (2 * Real.pi * (m.val : ℝ) / 12)) *
            ((fccShiftsZ e2 0 * triAreaZ e1 e2 : ℤ) : ℂ) * covShift (U_magB m) e_out ψ x
        else 0) =
      (-Complex.I * Real.sin (2 * Real.pi * (m.val : ℝ) / 12)) *
        ((∑ e1 : Fin 12, ∑ e2 : Fin 12,
          if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then fccShiftsZ e2 0 * triAreaZ e1 e2 else 0 : ℤ) : ℂ) *
        covShift (U_magB m) e_out ψ x := by
    intro e_out
    have hsplit_sum : (∑ e1 : Fin 12, ∑ e2 : Fin 12,
        if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then
          (-Complex.I * Real.sin (2 * Real.pi * (m.val : ℝ) / 12)) *
            ((fccShiftsZ e2 0 * triAreaZ e1 e2 : ℤ) : ℂ) * covShift (U_magB m) e_out ψ x
        else 0) =
        (-Complex.I * Real.sin (2 * Real.pi * (m.val : ℝ) / 12)) *
        (∑ e1 : Fin 12, ∑ e2 : Fin 12,
          ((if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then fccShiftsZ e2 0 * triAreaZ e1 e2 else 0 : ℤ) : ℂ)) *
        covShift (U_magB m) e_out ψ x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e2 _ => by split_ifs <;> simp
    rw [hsplit_sum]
    congr 2
    simp [Int.cast_sum]
  have hw_check : ∀ e_out : Fin 12,
      (∑ e1 : Fin 12, ∑ e2 : Fin 12,
        if isTriPairBool e1 e2 ∧ triOut e1 e2 = e_out then fccShiftsZ e2 0 * triAreaZ e1 e2 else 0) =
      2 * fccShiftsZ e_out 1 +
        2 * (if e_out = 4 ∨ e_out = 5 ∨ e_out = 10 ∨ e_out = 11 then fccShiftsZ e_out 1 else 0) := by
    decide +kernel
  simp_rw [hsum_comm2, hw_check]
  simp only [V_y_FCC, V_y_yz_FCC, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e_out _ => ?_
  split_ifs <;> push_cast <;> ring

private lemma isU1Conn_self_adjoint_covShift (U : FCC12 → Fin 12 → ℂ) (hU : IsU1Conn U)
    (e : Fin 12) (φ ψ : FCC12 → ℂ) :
    cInner φ (covShift U e ψ) = cInner (covShift U (fccOpp12 e) φ) ψ := by
  have hopp : ∀ y : FCC12, U (y + fccShiftVec (fccOpp12 e)) e = star (U y (fccOpp12 e)) := by
    intro y
    have h1 := hU.2 y (fccOpp12 e)
    rwa [fccOpp12_invol3] at h1
  calc cInner φ (covShift U e ψ)
      = ∑ x : FCC12, star (φ x) * (U x e * ψ (x + fccShiftVec e)) := rfl
    _ = ∑ y : FCC12, star (φ (y + fccShiftVec (fccOpp12 e))) *
          (U (y + fccShiftVec (fccOpp12 e)) e * ψ ((y + fccShiftVec (fccOpp12 e)) + fccShiftVec e)) :=
          (fcc_sum_addRight3 (fccShiftVec (fccOpp12 e)) _).symm
    _ = ∑ y : FCC12, star (U y (fccOpp12 e) * φ (y + fccShiftVec (fccOpp12 e))) * ψ y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hopp y, add_assoc, fccShiftVec_opp3, neg_add_cancel, add_zero, star_mul']
          ring

private lemma V_FCC_self_adjoint (U : FCC12 → Fin 12 → ℂ) (hU : IsU1Conn U)
    (φ ψ : FCC12 → ℂ) :
    cInner φ (V_x_FCC U ψ) = cInner (V_x_FCC U φ) ψ ∧
    cInner φ (V_y_FCC U ψ) = cInner (V_y_FCC U φ) ψ := by
  let oppEquiv : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12, fccOpp12_invol3, fccOpp12_invol3⟩
  have hsum_sa : ∀ (w : Fin 12 → ℤ), (∀ e, w (fccOpp12 e) = -w e) →
      cInner φ (fun x => (-Complex.I / 2) * ∑ e : Fin 12, (w e : ℂ) * covShift U e ψ x) =
      cInner (fun x => (-Complex.I / 2) * ∑ e : Fin 12, (w e : ℂ) * covShift U e φ x) ψ := by
    intro w hw
    have hc : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
      rw [Complex.star_def, map_div₀, map_neg, Complex.conj_I, map_ofNat]; ring
    have hL : cInner φ (fun x => (-Complex.I / 2) * ∑ e : Fin 12, (w e : ℂ) * covShift U e ψ x) =
        (-Complex.I / 2) * ∑ e : Fin 12, (w e : ℂ) * cInner φ (covShift U e ψ) := by
      simp only [cInner, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => by ring
    have hR : cInner (fun x => (-Complex.I / 2) * ∑ e : Fin 12, (w e : ℂ) * covShift U e φ x) ψ =
        (Complex.I / 2) * ∑ e : Fin 12, (w e : ℂ) * cInner (covShift U e φ) ψ := by
      simp only [cInner, star_mul', star_sum, hc, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
      have hwr : star (w e : ℂ) = (w e : ℂ) := by
        rw [Complex.star_def, map_intCast]
      rw [hwr]; ring
    rw [hL, hR]
    simp_rw [isU1Conn_self_adjoint_covShift U hU]
    rw [← Equiv.sum_comp oppEquiv (fun e => (w e : ℂ) * cInner (covShift U (fccOpp12 e) φ) ψ)]
    simp only [oppEquiv, Equiv.coe_fn_mk, fccOpp12_invol3, hw, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib, mul_neg]
    ring
  exact ⟨hsum_sa (fun e => fccShiftsZ e 0) (fun e => fccShiftsZ_opp3 e 0),
         hsum_sa (fun e => fccShiftsZ e 1) (fun e => fccShiftsZ_opp3 e 1)⟩

private lemma V_FCC_gauge_cov_clean (g : FCC12 → ℂ) (hg : ∀ y, ‖g y‖ = 1)
    (U : FCC12 → Fin 12 → ℂ) (ψ : FCC12 → ℂ) (x : FCC12) :
    V_x_FCC (gaugeAct g U) (fun y => g y * ψ y) x = g x * V_x_FCC U ψ x ∧
    V_y_FCC (gaugeAct g U) (fun y => g y * ψ y) x = g x * V_y_FCC U ψ x ∧
    K_x_FCC (gaugeAct g U) (fun y => g y * ψ y) x = g x * K_x_FCC U ψ x := by
  have hcov : ∀ e : Fin 12,
      covShift (gaugeAct g U) e (fun y => g y * ψ y) x = g x * covShift U e ψ x := by
    intro e
    unfold covShift gaugeAct
    have hnorm : star (g (x + fccShiftVec e)) * g (x + fccShiftVec e) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hg _]
      norm_num
    calc (g x * U x e * star (g (x + fccShiftVec e))) * (g (x + fccShiftVec e) * ψ (x + fccShiftVec e))
        = g x * U x e * (star (g (x + fccShiftVec e)) * g (x + fccShiftVec e)) * ψ (x + fccShiftVec e) := by ring
      _ = g x * (U x e * ψ (x + fccShiftVec e)) := by rw [hnorm, mul_one, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · unfold V_x_FCC; simp_rw [hcov]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · unfold V_y_FCC; simp_rw [hcov]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · unfold K_x_FCC; simp_rw [hcov]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

private lemma triAreaZ_of_sum4_zero :
    ∀ e1 e2 : Fin 12,
      (fccShiftsZ e1 0 + fccShiftsZ e2 0 + fccShiftsZ 4 0 = 0 ∧
       fccShiftsZ e1 1 + fccShiftsZ e2 1 + fccShiftsZ 4 1 = 0 ∧
       fccShiftsZ e1 2 + fccShiftsZ e2 2 + fccShiftsZ 4 2 = 0) →
      (triAreaZ e1 e2 = 1 ∨ triAreaZ e1 e2 = -1 ∨ triAreaZ e1 e2 = 0) := by
  decide +kernel

private lemma sum_VxVy_shift4_eq_neg_two :
    (∑ e1 : Fin 12, ∑ e2 : Fin 12,
      if (fccShiftsZ e1 0 + fccShiftsZ e2 0 + fccShiftsZ 4 0 = 0 ∧
          fccShiftsZ e1 1 + fccShiftsZ e2 1 + fccShiftsZ 4 1 = 0 ∧
          fccShiftsZ e1 2 + fccShiftsZ e2 2 + fccShiftsZ 4 2 = 0) then
        fccShiftsZ e1 0 * fccShiftsZ e2 1 * triAreaZ e1 e2 else 0) = (-2 : ℤ) := by
  decide +kernel

/-- **`FCC12` Peierls Magnetic & Electric Lorentz Force Theorem (`CRY-107`, `shape, not a result`):**
1. Uniform periodic Landau connection `U_magB m` satisfies `IsU1Conn`, uniform triangle holonomy
   `triHol (U_magB m) x e1 e2 e3 = phase12 (m * triAreaZ e1 e2)`, and nonzero flux `phase12 (-1) ≠ 1` on `(0, 8, 11)` at `m = 1`.
2. Gauge covariance & self-adjointness of `V_x_FCC, V_y_FCC`, gauge covariance of `i[covHop, V_x_FCC]`,
   and exact zero magnetic power (`[covHop, covHop] = 0` and vanishing on any `covHop` eigenstate).
3. Zero flux (`m = 0`) recovers Galileo inertia `[V_x, V_y] = 0` and `i[covHop, V_x] = 0`;
   unit flux (`m = 1`) breaks velocity commutativity `[V_x, V_y](δ_0)(s_4) = i/2 ≠ 0` and gives the exact
   full-operator Peierls Lorentz force identity `(-i)[covHop, V_x] = sin(2π m / 12)(4 V_y + 4 V_{y,yz}) + peierlsCurv2Hop_x`,
   strictly nonzero (`= 4`) on `ψ_test = δ_0 + i δ_{s_4}`.
4. Lattice electric field: BOTH interior static `V_elec_FCC E0` commutator `i[V_elec_FCC E0, V_x_FCC U] ψ x = E0 K_x_FCC U ψ x`
   AND globally periodic time-dependent Peierls `U_EB m q E_x t` derivative `d/dt V_x_FCC = q E_x K_x_FCC`. -/
theorem FCC12_Peierls_LorentzForce_And_ElectricAcceleration :
    (∀ m : ZMod 12, IsU1Conn (U_magB m) ∧
      (∀ (x : FCC12) (e1 e2 e3 : Fin 12), IsFccTri e1 e2 e3 →
        triHol (U_magB m) x e1 e2 e3 = phase12 (m * (triAreaZ e1 e2 : ZMod 12)))) ∧
    (∀ x : FCC12, triHol (U_magB 1) x 0 8 11 = phase12 (-1) ∧ triHol (U_magB 1) x 0 8 11 ≠ 1) ∧
    (∀ (g : FCC12 → ℂ), (∀ x, ‖g x‖ = 1) → ∀ (U : FCC12 → Fin 12 → ℂ), IsU1Conn U →
      ∀ (ψ φ : FCC12 → ℂ) (x : FCC12),
        V_x_FCC (gaugeAct g U) (fun y => g y * ψ y) x = g x * V_x_FCC U ψ x ∧
        V_y_FCC (gaugeAct g U) (fun y => g y * ψ y) x = g x * V_y_FCC U ψ x ∧
        cInner φ (V_x_FCC U ψ) = cInner (V_x_FCC U φ) ψ ∧
        cInner φ (V_y_FCC U ψ) = cInner (V_y_FCC U φ) ψ ∧
        Complex.I * (covHop (gaugeAct g U) (V_x_FCC (gaugeAct g U) (fun y => g y * ψ y)) x -
          V_x_FCC (gaugeAct g U) (covHop (gaugeAct g U) (fun y => g y * ψ y)) x) =
          g x * (Complex.I * (covHop U (V_x_FCC U ψ) x - V_x_FCC U (covHop U ψ) x)) ∧
        (∀ lam : ℂ, (∀ y, covHop U ψ y = lam * ψ y) →
          cInner ψ (fun y => Complex.I * (covHop U (V_x_FCC U ψ) y - V_x_FCC U (covHop U ψ) y)) = 0)) ∧
    (∀ ψ : FCC12 → ℂ,
      (∀ x, V_x_FCC (U_magB 0) (V_y_FCC (U_magB 0) ψ) x - V_y_FCC (U_magB 0) (V_x_FCC (U_magB 0) ψ) x = 0) ∧
      (∀ x, Complex.I * (covHop (U_magB 0) (V_x_FCC (U_magB 0) ψ) x -
        V_x_FCC (U_magB 0) (covHop (U_magB 0) ψ) x) = 0)) ∧
    (V_x_FCC (U_magB 1) (V_y_FCC (U_magB 1) (Pi.single 0 1)) (fccShiftVec 4) -
      V_y_FCC (U_magB 1) (V_x_FCC (U_magB 1) (Pi.single 0 1)) (fccShiftVec 4) = Complex.I / 2) ∧
    (∀ (m : ZMod 12) (ψ : FCC12 → ℂ) (x : FCC12),
      (-Complex.I) * (covHop (U_magB m) (V_x_FCC (U_magB m) ψ) x -
        V_x_FCC (U_magB m) (covHop (U_magB m) ψ) x) =
        Real.sin (2 * Real.pi * (m.val : ℝ) / 12) *
          (4 * V_y_FCC (U_magB m) ψ x + 4 * V_y_yz_FCC (U_magB m) ψ x) +
        peierlsCurv2Hop_x m ψ x) ∧
    (let ψ_p : FCC12 → ℂ := Pi.single 0 1 + Complex.I • Pi.single (fccShiftVec 4) 1
     (cInner ψ_p (V_y_FCC (U_magB 1) ψ_p)).re = 1 ∧
     (cInner ψ_p (fun x => (-Complex.I) * (covHop (U_magB 1) (V_x_FCC (U_magB 1) ψ_p) x -
       V_x_FCC (U_magB 1) (covHop (U_magB 1) ψ_p) x))).re = 4) ∧
    (∀ (U : FCC12 → Fin 12 → ℂ) (E0 : ℝ) (ψ : FCC12 → ℂ) (x : FCC12),
      1 ≤ (x.1 0).val → (x.1 0).val ≤ 10 →
      Complex.I * (V_elec_FCC E0 (V_x_FCC U ψ) x - V_x_FCC U (V_elec_FCC E0 ψ) x) =
        (E0 : ℂ) * K_x_FCC U ψ x) ∧
    (∀ (m : ZMod 12) (q E_x t : ℝ) (ψ : FCC12 → ℂ) (x : FCC12),
      IsU1Conn (U_EB m q E_x t) ∧
      HasDerivAt (fun s => V_x_FCC (U_EB m q E_x s) ψ x)
        (((q * E_x : ℝ) : ℂ) * K_x_FCC (U_EB m q E_x t) ψ x) t) := by
  have hAB := CleanCrystal_AharonovBohm_FlatTorus_And_Z2Flux_On_FCC12.1
  have hTri0811 : IsFccTri 0 8 11 := by
    unfold IsFccTri; decide
  refine ⟨fun m => ⟨U_magB_isU1Conn m, U_magB_triHol m⟩, fun x => ?_, ?_, ?_, ?_, covHop_Vx_comm_U_magB, ?_, ?_, ?_⟩
  · have ht := U_magB_triHol 1 x 0 8 11 hTri0811
    have ha : triAreaZ 0 8 = -1 := by decide
    rw [ha, Int.cast_neg, Int.cast_one, one_mul] at ht
    refine ⟨ht, ?_⟩
    rw [ht, show (-1 : ZMod 12) = ((-1 : ℤ) : ZMod 12) by norm_num, phase12_int_cast3 (-1)]
    intro heq
    have him := congrArg Complex.im heq
    rw [show (2 * Real.pi * ((-1 : ℤ) : ℝ) / 12) = -(Real.pi / 6) by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_six, Complex.one_im] at him
    norm_num at him
  · intro g hg U hU ψ φ x
    have hcov := V_FCC_gauge_cov_clean g hg U ψ x
    have hsa := V_FCC_self_adjoint U hU φ ψ
    have hAB_U := hAB g hg U hU
    have hgc : ∀ (f : FCC12 → ℂ) (y : FCC12),
        covHop (gaugeAct g U) (fun z => g z * f z) y = g y * covHop U f y :=
      fun f y => (hAB_U.2.1 f y).1
    have hV_fn : V_x_FCC (gaugeAct g U) (fun y => g y * ψ y) = fun y => g y * V_x_FCC U ψ y :=
      funext fun y => (V_FCC_gauge_cov_clean g hg U ψ y).1
    have hH_fn : covHop (gaugeAct g U) (fun y => g y * ψ y) = fun y => g y * covHop U ψ y :=
      funext fun y => hgc ψ y
    have hcomm_cov : Complex.I * (covHop (gaugeAct g U) (V_x_FCC (gaugeAct g U) (fun y => g y * ψ y)) x -
          V_x_FCC (gaugeAct g U) (covHop (gaugeAct g U) (fun y => g y * ψ y)) x) =
        g x * (Complex.I * (covHop U (V_x_FCC U ψ) x - V_x_FCC U (covHop U ψ) x)) := by
      rw [hV_fn, hH_fn, hgc (V_x_FCC U ψ) x, (V_FCC_gauge_cov_clean g hg U (covHop U ψ) x).1]
      ring
    refine ⟨hcov.1, hcov.2.1, hsa.1, hsa.2, hcomm_cov, fun lam heig => ?_⟩
    have hH_sa : cInner ψ (covHop U (V_x_FCC U ψ)) = cInner (covHop U ψ) (V_x_FCC U ψ) :=
      hAB_U.2.2.2.1 ψ (V_x_FCC U ψ)
    have hc1 : cInner ψ (fun y => Complex.I * (covHop U (V_x_FCC U ψ) y - V_x_FCC U (covHop U ψ) y)) =
        Complex.I * (cInner ψ (covHop U (V_x_FCC U ψ)) - cInner ψ (V_x_FCC U (covHop U ψ))) := by
      simp only [cInner, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hc1, hH_sa]
    have hL : cInner (covHop U ψ) (V_x_FCC U ψ) = star lam * cInner ψ (V_x_FCC U ψ) := by
      simp only [cInner, heig, star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : cInner ψ (V_x_FCC U (covHop U ψ)) = lam * cInner ψ (V_x_FCC U ψ) := by
      have heq_f : covHop U ψ = fun y => lam * ψ y := funext heig
      have hVlam : ∀ y, V_x_FCC U (fun z => lam * ψ z) y = lam * V_x_FCC U ψ y := by
        intro y; unfold V_x_FCC covShift
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq_f]
      simp only [cInner, hVlam, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    -- Wait: since covHop U is self-adjoint and V_x_FCC is Hermitian, eig lam is real!
    -- Even better: for cInner ψ (V_x_FCC U ψ) real AND lam real:
    have hreal : star lam * cInner ψ (V_x_FCC U ψ) = lam * cInner ψ (V_x_FCC U ψ) := by
      -- Either ψ = 0 (both 0) or lam is real since cInner ψ (covHop U ψ) = cInner (covHop U ψ) ψ
      by_cases hnorm0 : cInner ψ ψ = 0
      · have hψ0 : ∀ y, ψ y = 0 := by
          intro y
          have hnn : ∀ z : FCC12, 0 ≤ (star (ψ z) * ψ z).re := fun z => by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]; exact Complex.normSq_nonneg _
          have hsum0 : (cInner ψ ψ).re = 0 := by rw [hnorm0, Complex.zero_re]
          rw [cInner, Complex.re_sum] at hsum0
          have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hnn z)).mp hsum0 y (Finset.mem_univ y)
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_zero] at hz
          exact hz
        simp [cInner, hψ0, V_x_FCC, covShift]
      · have hlam_real : star lam = lam := by
          have hs := hAB_U.2.2.2.1 ψ ψ
          have h1 : cInner ψ (covHop U ψ) = lam * cInner ψ ψ := by
            simp only [cInner, heig, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          have h2 : cInner (covHop U ψ) ψ = star lam * cInner ψ ψ := by
            simp only [cInner, heig, star_mul', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [h1, h2] at hs
          exact (mul_right_cancel₀ hnorm0 hs).symm
        rw [hlam_real]
    rw [hL, hR, hreal, sub_self, mul_zero]
  · intro ψ
    have hU0 : U_magB 0 = fun _ _ => 1 := by
      ext x e; unfold U_magB; simp [phase12_zero3]
    have hT_comm : ∀ (e1 e2 : Fin 12) (φ : FCC12 → ℂ) (x : FCC12),
        covShift (U_magB 0) e1 (covShift (U_magB 0) e2 φ) x =
        covShift (U_magB 0) e2 (covShift (U_magB 0) e1 φ) x := by
      intro e1 e2 φ x
      simp [covShift, hU0, add_assoc, add_comm (fccShiftVec e1) (fccShiftVec e2)]
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp only [V_x_FCC, V_y_FCC, covShift, hU0, one_mul]
      have hl : (∑ e1 : Fin 12, (fccShiftsZ e1 0 : ℂ) * (-Complex.I / 2 *
            ∑ e2 : Fin 12, (fccShiftsZ e2 1 : ℂ) * ψ (x + fccShiftVec e1 + fccShiftVec e2))) =
          ∑ e2 : Fin 12, (fccShiftsZ e2 1 : ℂ) * (-Complex.I / 2 *
            ∑ e1 : Fin 12, (fccShiftsZ e1 0 : ℂ) * ψ (x + fccShiftVec e2 + fccShiftVec e1)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e2 _ => Finset.sum_congr rfl fun e1 _ => ?_
        rw [add_assoc, add_comm (fccShiftVec e1) (fccShiftVec e2), ← add_assoc]
        ring
      calc (-Complex.I / 2) * ∑ e1 : Fin 12, (fccShiftsZ e1 0 : ℂ) * ((-Complex.I / 2) *
              ∑ e2 : Fin 12, (fccShiftsZ e2 1 : ℂ) * ψ (x + fccShiftVec e1 + fccShiftVec e2)) -
            (-Complex.I / 2) * ∑ e2 : Fin 12, (fccShiftsZ e2 1 : ℂ) * ((-Complex.I / 2) *
              ∑ e1 : Fin 12, (fccShiftsZ e1 0 : ℂ) * ψ (x + fccShiftVec e2 + fccShiftVec e1))
          = (-Complex.I / 2) * (∑ e1 : Fin 12, (fccShiftsZ e1 0 : ℂ) * ((-Complex.I / 2) *
              ∑ e2 : Fin 12, (fccShiftsZ e2 1 : ℂ) * ψ (x + fccShiftVec e1 + fccShiftVec e2)) -
              ∑ e2 : Fin 12, (fccShiftsZ e2 1 : ℂ) * ((-Complex.I / 2) *
              ∑ e1 : Fin 12, (fccShiftsZ e1 0 : ℂ) * ψ (x + fccShiftVec e2 + fccShiftVec e1))) := by ring
        _ = 0 := by rw [hl, sub_self, mul_zero]
    · have hc := covHop_Vx_comm_U_magB 0 ψ x
      have hzero : (-Complex.I) * (covHop (U_magB 0) (V_x_FCC (U_magB 0) ψ) x -
          V_x_FCC (U_magB 0) (covHop (U_magB 0) ψ) x) = 0 := by
        rw [hc]
        simp [peierlsCurv2Hop_x]
      linear_combination -hzero
  · have hc4 : ∀ e1 e2 : Fin 12,
        (fccShiftVec (4 : Fin 12) + fccShiftVec e1 + fccShiftVec e2 = 0) ↔
        (fccShiftsZ e1 0 + fccShiftsZ e2 0 + fccShiftsZ 4 0 = 0 ∧
         fccShiftsZ e1 1 + fccShiftsZ e2 1 + fccShiftsZ 4 1 = 0 ∧
         fccShiftsZ e1 2 + fccShiftsZ e2 2 + fccShiftsZ 4 2 = 0) := by
      decide +kernel
    -- Notice [V_x, V_y] on delta_0 at s_4 picks out ONLY pairs with s1 + s2 = s_10 = -s_4!
    have hVxy : V_x_FCC (U_magB 1) (V_y_FCC (U_magB 1) (Pi.single 0 1)) (fccShiftVec 4) -
        V_y_FCC (U_magB 1) (V_x_FCC (U_magB 1) (Pi.single 0 1)) (fccShiftVec 4) =
        ∑ e1 : Fin 12, ∑ e2 : Fin 12,
          ((-Complex.I / 2) * (-Complex.I / 2) * (fccShiftsZ e1 0 : ℂ) * (fccShiftsZ e2 1 : ℂ) *
            (2 * Complex.I * Real.sin (2 * Real.pi * ((1 : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12)) *
            avgLinkPhase 1 (fccShiftVec 4) e1 e2 * (Pi.single 0 1 : FCC12 → ℂ) (fccShiftVec 4 + fccShiftVec e1 + fccShiftVec e2)) := by
      have hcomm : ∀ e1 e2,
          covShift (U_magB 1) e1 (covShift (U_magB 1) e2 (Pi.single 0 1 : FCC12 → ℂ)) (fccShiftVec 4) -
          covShift (U_magB 1) e2 (covShift (U_magB 1) e1 (Pi.single 0 1 : FCC12 → ℂ)) (fccShiftVec 4) =
          (2 * Complex.I * Real.sin (2 * Real.pi * (((1 : ZMod 12).val : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12)) *
            avgLinkPhase 1 (fccShiftVec 4) e1 e2 * (Pi.single 0 1 : FCC12 → ℂ) (fccShiftVec 4 + fccShiftVec e1 + fccShiftVec e2) :=
        fun e1 e2 => covShift_U_magB_comm 1 e1 e2 (Pi.single 0 1 : FCC12 → ℂ) (fccShiftVec 4)
      unfold V_x_FCC V_y_FCC
      have h_exp1 : (-Complex.I / 2) * ∑ e1 : Fin 12, (fccShiftsZ e1 0 : ℂ) * covShift (U_magB 1) e1
            (fun y => (-Complex.I / 2) * ∑ e2 : Fin 12, (fccShiftsZ e2 1 : ℂ) * covShift (U_magB 1) e2 (Pi.single 0 1) y) (fccShiftVec 4) =
          ∑ e1 : Fin 12, ∑ e2 : Fin 12,
            ((-Complex.I / 2) * (-Complex.I / 2) * (fccShiftsZ e1 0 : ℂ) * (fccShiftsZ e2 1 : ℂ)) *
              covShift (U_magB 1) e1 (covShift (U_magB 1) e2 (Pi.single 0 1)) (fccShiftVec 4) := by
        simp_rw [covShift, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h_exp2 : (-Complex.I / 2) * ∑ e2 : Fin 12, (fccShiftsZ e2 1 : ℂ) * covShift (U_magB 1) e2
            (fun y => (-Complex.I / 2) * ∑ e1 : Fin 12, (fccShiftsZ e1 0 : ℂ) * covShift (U_magB 1) e1 (Pi.single 0 1) y) (fccShiftVec 4) =
          ∑ e1 : Fin 12, ∑ e2 : Fin 12,
            ((-Complex.I / 2) * (-Complex.I / 2) * (fccShiftsZ e1 0 : ℂ) * (fccShiftsZ e2 1 : ℂ)) *
              covShift (U_magB 1) e2 (covShift (U_magB 1) e1 (Pi.single 0 1)) (fccShiftVec 4) := by
        rw [Finset.sum_comm]; simp_rw [covShift, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h_exp1, h_exp2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e2 _ => ?_
      rw [← mul_sub, hcomm e1 e2]
      have hv1 : ((1 : ZMod 12).val : ℝ) = 1 := by
        have : (1 : ZMod 12).val = 1 := by decide
        rw [this]; norm_num
      rw [hv1]; ring
    rw [hVxy]
    have hterms : ∀ e1 e2 : Fin 12,
        ((-Complex.I / 2) * (-Complex.I / 2) * (fccShiftsZ e1 0 : ℂ) * (fccShiftsZ e2 1 : ℂ) *
          (2 * Complex.I * Real.sin (2 * Real.pi * ((1 : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12)) *
          avgLinkPhase 1 (fccShiftVec 4) e1 e2 * (Pi.single 0 1 : FCC12 → ℂ) (fccShiftVec 4 + fccShiftVec e1 + fccShiftVec e2)) =
        (-Complex.I / 4) * ((if (fccShiftsZ e1 0 + fccShiftsZ e2 0 + fccShiftsZ 4 0 = 0 ∧
            fccShiftsZ e1 1 + fccShiftsZ e2 1 + fccShiftsZ 4 1 = 0 ∧
            fccShiftsZ e1 2 + fccShiftsZ e2 2 + fccShiftsZ 4 2 = 0) then
          (fccShiftsZ e1 0 * fccShiftsZ e2 1 * triAreaZ e1 e2 : ℤ) else 0 : ℤ) : ℂ) := by
      intro e1 e2
      rw [Pi.single_apply]
      by_cases hsum0 : fccShiftsZ e1 0 + fccShiftsZ e2 0 + fccShiftsZ 4 0 = 0 ∧
          fccShiftsZ e1 1 + fccShiftsZ e2 1 + fccShiftsZ 4 1 = 0 ∧
          fccShiftsZ e1 2 + fccShiftsZ e2 2 + fccShiftsZ 4 2 = 0
      · have h0_eq : fccShiftVec (4 : Fin 12) + fccShiftVec e1 + fccShiftVec e2 = 0 :=
          (hc4 e1 e2).mpr hsum0
        rw [if_pos h0_eq, if_pos hsum0]
        have harea : triAreaZ e1 e2 = 1 ∨ triAreaZ e1 e2 = -1 ∨ triAreaZ e1 e2 = 0 :=
          triAreaZ_of_sum4_zero e1 e2 hsum0
        have havg1 : avgLinkPhase 1 (fccShiftVec 4) e1 e2 = 1 := by
          unfold avgLinkPhase
          have hexp0 : (1 : ZMod 12) * (fccShifts12 e1 0 + fccShifts12 e2 0) *
              (2 * (fccShiftVec 4).1 1 + fccShifts12 e1 1 + fccShifts12 e2 1) = 0 := by
            have hs4x : fccShiftsZ 4 0 = 0 := by decide
            have h0z : fccShiftsZ e1 0 + fccShiftsZ e2 0 = 0 := by linarith [hsum0.1]
            rw [← fccShiftsZ_cast3, ← fccShiftsZ_cast3, ← Int.cast_add, h0z, Int.cast_zero, mul_zero, zero_mul]
          rw [hexp0, phase12_zero3]
        have hsin1 : Real.sin (2 * Real.pi * ((1 : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12) =
            (triAreaZ e1 e2 : ℝ) * (1 / 2) := by
          rcases harea with ha | ha | ha <;> rw [ha]
          · rw [show (2 * Real.pi * ((1 : ℝ) * ((1 : ℤ) : ℝ)) / 12) = Real.pi / 6 by push_cast; ring,
              Real.sin_pi_div_six]; norm_num
          · rw [show (2 * Real.pi * ((1 : ℝ) * ((-1 : ℤ) : ℝ)) / 12) = -(Real.pi / 6) by push_cast; ring,
              Real.sin_neg, Real.sin_pi_div_six]; norm_num
          · simp
        rw [havg1, hsin1, mul_one]
        calc (-Complex.I / 2) * (-Complex.I / 2) * (fccShiftsZ e1 0 : ℂ) * (fccShiftsZ e2 1 : ℂ) *
              (2 * Complex.I * (((triAreaZ e1 e2 : ℝ) * (1 / 2) : ℝ) : ℂ)) * 1
            = ((Complex.I * Complex.I) / 4) * Complex.I *
                ((fccShiftsZ e1 0 * fccShiftsZ e2 1 * triAreaZ e1 e2 : ℤ) : ℂ) := by push_cast; ring
          _ = (-1 / 4 : ℂ) * Complex.I * _ := by rw [Complex.I_mul_I]
          _ = (-Complex.I / 4) * _ := by ring
      · have h0_ne : fccShiftVec (4 : Fin 12) + fccShiftVec e1 + fccShiftVec e2 ≠ 0 :=
          fun h => hsum0 ((hc4 e1 e2).mp h)
        rw [if_neg h0_ne, if_neg hsum0]
        simp
    calc ∑ e1 : Fin 12, ∑ e2 : Fin 12,
          ((-Complex.I / 2) * (-Complex.I / 2) * (fccShiftsZ e1 0 : ℂ) * (fccShiftsZ e2 1 : ℂ) *
            (2 * Complex.I * Real.sin (2 * Real.pi * ((1 : ℝ) * (triAreaZ e1 e2 : ℝ)) / 12)) *
            avgLinkPhase 1 (fccShiftVec 4) e1 e2 * (Pi.single 0 1 : FCC12 → ℂ) (fccShiftVec 4 + fccShiftVec e1 + fccShiftVec e2))
        = ∑ e1 : Fin 12, ∑ e2 : Fin 12,
            (-Complex.I / 4) * ((if (fccShiftsZ e1 0 + fccShiftsZ e2 0 + fccShiftsZ 4 0 = 0 ∧
                fccShiftsZ e1 1 + fccShiftsZ e2 1 + fccShiftsZ 4 1 = 0 ∧
                fccShiftsZ e1 2 + fccShiftsZ e2 2 + fccShiftsZ 4 2 = 0) then
              fccShiftsZ e1 0 * fccShiftsZ e2 1 * triAreaZ e1 e2 else 0 : ℤ) : ℂ) := by
          refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => hterms e1 e2
      _ = (-Complex.I / 4) * (((∑ e1 : Fin 12, ∑ e2 : Fin 12,
            if (fccShiftsZ e1 0 + fccShiftsZ e2 0 + fccShiftsZ 4 0 = 0 ∧
                fccShiftsZ e1 1 + fccShiftsZ e2 1 + fccShiftsZ 4 1 = 0 ∧
                fccShiftsZ e1 2 + fccShiftsZ e2 2 + fccShiftsZ 4 2 = 0) then
              fccShiftsZ e1 0 * fccShiftsZ e2 1 * triAreaZ e1 e2 else 0 : ℤ) : ℂ)) := by
          simp_rw [← Finset.mul_sum]; push_cast; rfl
      _ = (-Complex.I / 4) * ((-2 : ℤ) : ℂ) := by rw [sum_VxVy_shift4_eq_neg_two]
      _ = Complex.I / 2 := by push_cast; ring
  · let ψ_p : FCC12 → ℂ := Pi.single 0 1 + Complex.I • Pi.single (fccShiftVec 4) 1
    have h4ne0 : fccShiftVec (4 : Fin 12) ≠ 0 := by decide
    have hψ_at : ∀ y : FCC12,
        ψ_p y = (if y = 0 then 1 else 0) + Complex.I * (if y = fccShiftVec 4 then 1 else 0) := by
      intro y
      simp [ψ_p, Pi.single_apply, eq_comm]
    have hψ0 : ψ_p 0 = 1 := by simp [hψ_at, h4ne0.symm]
    have hψ4 : ψ_p (fccShiftVec 4) = Complex.I := by simp [hψ_at, h4ne0]
    have hcInner_p : ∀ f : FCC12 → ℂ, cInner ψ_p f = f 0 + (-Complex.I) * f (fccShiftVec 4) := by
      intro f
      unfold cInner
      have hterm : ∀ y : FCC12,
          star (ψ_p y) * f y =
            (if y = 0 then f 0 else 0) + (if y = fccShiftVec 4 then (-Complex.I) * f (fccShiftVec 4) else 0) := by
        intro y
        by_cases hy0 : y = 0
        · subst hy0; rw [if_pos rfl, if_neg h4ne0.symm, hψ0]; simp
        · by_cases hy4 : y = fccShiftVec 4
          · subst hy4; rw [if_neg h4ne0, if_pos rfl, hψ4]; simp [mul_comm]
          · rw [if_neg hy0, if_neg hy4, hψ_at y, if_neg hy0, if_neg hy4]; simp
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0_supp : ∀ e : Fin 12, (0 : FCC12) + fccShiftVec e ≠ 0 ∧
        ((0 : FCC12) + fccShiftVec e = fccShiftVec 4 ↔ e = 4) := by decide
    have h4_supp : ∀ e : Fin 12,
        (fccShiftVec (4 : Fin 12) + fccShiftVec e = 0 ↔ e = 10) ∧
        fccShiftVec (4 : Fin 12) + fccShiftVec e ≠ fccShiftVec 4 := by decide
    have hU04 : U_magB 1 0 4 = 1 := by
      have h40 : fccShifts12 4 0 = 0 := by decide
      simp [U_magB, h40, phase12_zero3]
    have hU410 : U_magB 1 (fccShiftVec 4) 10 = 1 := by
      have h100 : fccShifts12 10 0 = 0 := by decide
      simp [U_magB, h100, phase12_zero3]
    have hVy0 : V_y_FCC (U_magB 1) ψ_p 0 = (1 / 2 : ℂ) := by
      unfold V_y_FCC
      have hs : (∑ e : Fin 12, (fccShiftsZ e 1 : ℂ) * covShift (U_magB 1) e ψ_p 0) =
          (fccShiftsZ 4 1 : ℂ) * covShift (U_magB 1) 4 ψ_p 0 := by
        refine Finset.sum_eq_single 4 (fun e _ he => ?_) (fun h => False.elim (h (Finset.mem_univ 4)))
        have hne0 : fccShiftVec e ≠ 0 := by simpa [zero_add] using (h0_supp e).1
        have hne4 : fccShiftVec e ≠ fccShiftVec 4 := fun hq => he ((h0_supp e).2.mp (by simpa [zero_add] using hq))
        simp [covShift, hψ_at, hne0, hne4]
      have hz41 : fccShiftsZ 4 1 = 1 := by decide
      rw [hs, covShift, zero_add, hU04, hψ4, hz41]
      push_cast
      calc (-Complex.I / 2) * (1 * (1 * Complex.I)) = (-(Complex.I * Complex.I)) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
    have hVy4 : V_y_FCC (U_magB 1) ψ_p (fccShiftVec 4) = Complex.I / 2 := by
      unfold V_y_FCC
      have hs : (∑ e : Fin 12, (fccShiftsZ e 1 : ℂ) * covShift (U_magB 1) e ψ_p (fccShiftVec 4)) =
          (fccShiftsZ 10 1 : ℂ) * covShift (U_magB 1) 10 ψ_p (fccShiftVec 4) := by
        refine Finset.sum_eq_single 10 (fun e _ he => ?_) (fun h => False.elim (h (Finset.mem_univ 10)))
        have hne0 : fccShiftVec (4 : Fin 12) + fccShiftVec e ≠ 0 := fun hq => he ((h4_supp e).1.mp hq)
        have hne4 : fccShiftVec (4 : Fin 12) + fccShiftVec e ≠ fccShiftVec 4 := (h4_supp e).2
        simp [covShift, hψ_at, hne0, hne4]
      have hz101 : fccShiftsZ 10 1 = -1 := by decide
      have h4add10 : fccShiftVec (4 : Fin 12) + fccShiftVec 10 = 0 := by decide
      rw [hs, covShift, h4add10, hU410, hψ0, hz101]
      push_cast; ring
    have hVyyz0 : V_y_yz_FCC (U_magB 1) ψ_p 0 = (1 / 2 : ℂ) := by
      unfold V_y_yz_FCC
      have hs : (∑ e : Fin 12,
          if e = 4 ∨ e = 5 ∨ e = 10 ∨ e = 11 then (fccShiftsZ e 1 : ℂ) * covShift (U_magB 1) e ψ_p 0 else 0) =
          (fccShiftsZ 4 1 : ℂ) * covShift (U_magB 1) 4 ψ_p 0 := by
        refine Finset.sum_eq_single 4 (fun e _ he => ?_) (fun h => False.elim (h (Finset.mem_univ 4)))
        have hne0 : fccShiftVec e ≠ 0 := by simpa [zero_add] using (h0_supp e).1
        have hne4 : fccShiftVec e ≠ fccShiftVec 4 := fun hq => he ((h0_supp e).2.mp (by simpa [zero_add] using hq))
        split_ifs <;> simp [covShift, hψ_at, hne0, hne4]
      have hz41 : fccShiftsZ 4 1 = 1 := by decide
      rw [hs, covShift, zero_add, hU04, hψ4, hz41]
      push_cast
      calc (-Complex.I / 2) * (1 * (1 * Complex.I)) = (-(Complex.I * Complex.I)) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
    have hVyyz4 : V_y_yz_FCC (U_magB 1) ψ_p (fccShiftVec 4) = Complex.I / 2 := by
      unfold V_y_yz_FCC
      have hs : (∑ e : Fin 12,
          if e = 4 ∨ e = 5 ∨ e = 10 ∨ e = 11 then
            (fccShiftsZ e 1 : ℂ) * covShift (U_magB 1) e ψ_p (fccShiftVec 4) else 0) =
          (fccShiftsZ 10 1 : ℂ) * covShift (U_magB 1) 10 ψ_p (fccShiftVec 4) := by
        refine Finset.sum_eq_single 10 (fun e _ he => ?_) (fun h => False.elim (h (Finset.mem_univ 10)))
        have hne0 : fccShiftVec (4 : Fin 12) + fccShiftVec e ≠ 0 := fun hq => he ((h4_supp e).1.mp hq)
        have hne4 : fccShiftVec (4 : Fin 12) + fccShiftVec e ≠ fccShiftVec 4 := (h4_supp e).2
        split_ifs <;> simp [covShift, hψ_at, hne0, hne4]
      have hz101 : fccShiftsZ 10 1 = -1 := by decide
      have h4add10 : fccShiftVec (4 : Fin 12) + fccShiftVec 10 = 0 := by decide
      rw [hs, covShift, h4add10, hU410, hψ0, hz101]
      push_cast; ring
    have h2hop_miss : ∀ e1 e2 : Fin 12, isTriPairBool e1 e2 = false → triAreaZ e1 e2 ≠ 0 →
        ((0 : FCC12) + fccShiftVec e1 + fccShiftVec e2 ≠ 0 ∧
         (0 : FCC12) + fccShiftVec e1 + fccShiftVec e2 ≠ fccShiftVec 4 ∧
         fccShiftVec (4 : Fin 12) + fccShiftVec e1 + fccShiftVec e2 ≠ 0 ∧
         fccShiftVec (4 : Fin 12) + fccShiftVec e1 + fccShiftVec e2 ≠ fccShiftVec 4) := by
      decide +kernel
    have hcurv0 : peierlsCurv2Hop_x 1 ψ_p 0 = 0 := by
      unfold peierlsCurv2Hop_x
      refine Finset.sum_eq_zero fun e1 _ => Finset.sum_eq_zero fun e2 _ => ?_
      cases htri : isTriPairBool e1 e2
      · by_cases ha : triAreaZ e1 e2 = 0
        · simp [htri, ha]
        · obtain ⟨hn1, hn2, _, _⟩ := h2hop_miss e1 e2 htri ha
          rw [zero_add] at hn1 hn2
          simp [htri, hψ_at, hn1, hn2]
      · simp [htri]
    have hcurv4 : peierlsCurv2Hop_x 1 ψ_p (fccShiftVec 4) = 0 := by
      unfold peierlsCurv2Hop_x
      refine Finset.sum_eq_zero fun e1 _ => Finset.sum_eq_zero fun e2 _ => ?_
      cases htri : isTriPairBool e1 e2
      · by_cases ha : triAreaZ e1 e2 = 0
        · simp [htri, ha]
        · obtain ⟨_, _, hn3, hn4⟩ := h2hop_miss e1 e2 htri ha
          simp [htri, hψ_at, hn3, hn4]
      · simp [htri]
    refine ⟨?_, ?_⟩
    · rw [hcInner_p, hVy0, hVy4]
      have hval : (1 / 2 : ℂ) + (-Complex.I) * (Complex.I / 2) = 1 := by
        calc (1 / 2 : ℂ) + (-Complex.I) * (Complex.I / 2) = 1 / 2 - (Complex.I * Complex.I) / 2 := by ring
          _ = 1 := by rw [Complex.I_mul_I]; ring
      rw [hval, Complex.one_re]
    · rw [hcInner_p, covHop_Vx_comm_U_magB 1 ψ_p 0, covHop_Vx_comm_U_magB 1 ψ_p (fccShiftVec 4),
        hVy0, hVyyz0, hcurv0, hVy4, hVyyz4, hcurv4]
      have hsin_half : Real.sin (2 * Real.pi * ((1 : ZMod 12).val : ℝ) / 12) = 1 / 2 := by
        have hv1 : ((1 : ZMod 12).val : ℝ) = 1 := by
          have : (1 : ZMod 12).val = 1 := by decide
          rw [this]; norm_num
        rw [hv1, show 2 * Real.pi * 1 / 12 = Real.pi / 6 by ring, Real.sin_pi_div_six]
      rw [hsin_half]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hval4 : ((1 / 2 : ℂ) * (4 * (1 / 2) + 4 * (1 / 2)) + 0) +
          (-Complex.I) * ((1 / 2 : ℂ) * (4 * (Complex.I / 2) + 4 * (Complex.I / 2)) + 0) = 4 := by
        calc ((1 / 2 : ℂ) * (4 * (1 / 2) + 4 * (1 / 2)) + 0) +
              (-Complex.I) * ((1 / 2 : ℂ) * (4 * (Complex.I / 2) + 4 * (Complex.I / 2)) + 0)
            = (2 : ℂ) - 2 * (Complex.I * Complex.I) := by ring
          _ = 4 := by rw [Complex.I_mul_I]; ring
      rw [hval4]
      norm_num
  · -- Static interior electric force commutator i [V_elec_FCC E0, V_x_FCC U] = E0 K_x_FCC
    intro U E0 ψ x hx1 hx10
    have hshift_val : ∀ e : Fin 12,
        ((x + fccShiftVec e).1 0).val = (x.1 0).val + fccShiftsZ e 0 := by
      -- For 1 ≤ x_0 ≤ 10 and s_{e,0} ∈ {-1, 0, 1}, (x_0 + s_{e,0}).val = x_0.val + s_{e,0} in ℤ!
      intro e
      have h0 : fccShiftsZ e 0 = -1 ∨ fccShiftsZ e 0 = 0 ∨ fccShiftsZ e 0 = 1 := by
        fin_cases e <;> decide
      have hcast : ((x + fccShiftVec e).1 0) = x.1 0 + (fccShiftsZ e 0 : ZMod 12) := by
        simp [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec, fccShiftsZ_cast3]
      rw [hcast]
      have hlt : (x.1 0).val < 12 := ZMod.val_lt _
      rcases h0 with he | he | he <;> rw [he]
      · have hsum_val : ((x.1 0 + ((-1 : ℤ) : ZMod 12)).val : ℤ) = (x.1 0).val - 1 := by
          have : x.1 0 + ((-1 : ℤ) : ZMod 12) = (((x.1 0).val - 1 : ℕ) : ZMod 12) := by
            rw [Nat.cast_sub hx1, Nat.cast_one, ZMod.natCast_zmod_val]; simp; ring
          rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        omega
      · simp
      · have hsum_val : ((x.1 0 + ((1 : ℤ) : ZMod 12)).val : ℤ) = (x.1 0).val + 1 := by
          have : x.1 0 + ((1 : ℤ) : ZMod 12) = (((x.1 0).val + 1 : ℕ) : ZMod 12) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        omega
    unfold V_elec_FCC V_x_FCC K_x_FCC covShift
    have h_diff : ∀ e : Fin 12,
        (-((E0 * (x.1 0).val : ℝ) : ℂ) * ((-Complex.I / 2) * ((fccShiftsZ e 0 : ℂ) * (U x e * ψ (x + fccShiftVec e)))) -
         (-Complex.I / 2) * ((fccShiftsZ e 0 : ℂ) * (U x e * (-((E0 * ((x + fccShiftVec e).1 0).val : ℝ) : ℂ) * ψ (x + fccShiftVec e))))) =
        (-Complex.I / 2) * (E0 : ℂ) * ((fccShiftsZ e 0 : ℂ) * (fccShiftsZ e 0 : ℂ)) * (U x e * ψ (x + fccShiftVec e)) := by
      intro e
      have hv : (((x + fccShiftVec e).1 0).val : ℂ) = ((x.1 0).val : ℂ) + (fccShiftsZ e 0 : ℂ) := by
        exact_mod_cast hshift_val e
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, hv]
      ring
    calc Complex.I *
          ((-((E0 * (x.1 0).val : ℝ) : ℂ) * ((-Complex.I / 2) * ∑ e : Fin 12, (fccShiftsZ e 0 : ℂ) * (U x e * ψ (x + fccShiftVec e)))) -
           (-Complex.I / 2) * ∑ e : Fin 12, (fccShiftsZ e 0 : ℂ) * (U x e * (-((E0 * ((x + fccShiftVec e).1 0).val : ℝ) : ℂ) * ψ (x + fccShiftVec e))))
        = Complex.I * ∑ e : Fin 12,
            (-((E0 * (x.1 0).val : ℝ) : ℂ) * ((-Complex.I / 2) * ((fccShiftsZ e 0 : ℂ) * (U x e * ψ (x + fccShiftVec e)))) -
             (-Complex.I / 2) * ((fccShiftsZ e 0 : ℂ) * (U x e * (-((E0 * ((x + fccShiftVec e).1 0).val : ℝ) : ℂ) * ψ (x + fccShiftVec e))))) := by
            congr 1; simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = Complex.I * ∑ e : Fin 12, (-Complex.I / 2) * (E0 : ℂ) * ((fccShiftsZ e 0 : ℂ) * (fccShiftsZ e 0 : ℂ)) * (U x e * ψ (x + fccShiftVec e)) := by
            congr 1; exact Finset.sum_congr rfl fun e _ => h_diff e
      _ = (E0 : ℂ) * ((1 / 2 : ℂ) * ∑ e : Fin 12, ((fccShiftsZ e 0 ^ 2 : ℤ) : ℂ) * (U x e * ψ (x + fccShiftVec e))) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
              calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
                _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
            push_cast
            calc Complex.I * ((-Complex.I / 2) * (E0 : ℂ) * ((fccShiftsZ e 0 : ℂ) * (fccShiftsZ e 0 : ℂ)) * (U x e * ψ (x + fccShiftVec e)))
                = (Complex.I * (-Complex.I / 2)) * (E0 : ℂ) * ((fccShiftsZ e 0 : ℂ) ^ 2) * (U x e * ψ (x + fccShiftVec e)) := by ring
              _ = _ := by rw [hI]; ring
  · -- Time-dependent Peierls U_EB m q E_x t
    intro m q E_x t ψ x
    refine ⟨⟨fun y e => ?_, fun y e => ?_⟩, ?_⟩
    · unfold U_EB
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (U_magB_isU1Conn m).1 y e
    · unfold U_EB
      have hopp_z : (fccShiftsZ (fccOpp12 e) 0 : ℝ) = -(fccShiftsZ e 0 : ℝ) := by
        exact_mod_cast fccShiftsZ_opp3 e 0
      rw [hopp_z, star_mul']
      have he1 : star (Complex.exp (((q * E_x * t * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((q * E_x * t * -(fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp [Complex.conj_I]
      rw [he1, (U_magB_isU1Conn m).2 y e]
    · have hterm : ∀ e : Fin 12,
          HasDerivAt (fun s => (fccShiftsZ e 0 : ℂ) * covShift (U_EB m q E_x s) e ψ x)
            (((q * E_x : ℝ) : ℂ) * Complex.I * ((fccShiftsZ e 0 ^ 2 : ℤ) : ℂ) *
              covShift (U_EB m q E_x t) e ψ x) t := by
        intro e
        have hin : HasDerivAt (fun s : ℝ => ((q * E_x * s * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I)
            (((q * E_x * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I) t := by
          have hid : HasDerivAt (fun s : ℝ => ((q * E_x * s * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ))
              ((q * E_x * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) t := by
            simpa [mul_one] using (((hasDerivAt_id t).const_mul (q * E_x)).mul_const (fccShiftsZ e 0 : ℝ)).ofReal_comp
          exact hid.mul_const Complex.I
        have hexp : HasDerivAt (fun s : ℝ => Complex.exp (((q * E_x * s * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I))
            (Complex.exp (((q * E_x * t * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I) *
              (((q * E_x * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I)) t := hin.cexp
        have hmul := (hexp.mul_const (U_magB m x e * ψ (x + fccShiftVec e))).const_mul (fccShiftsZ e 0 : ℂ)
        have hfn : (fun s => (fccShiftsZ e 0 : ℂ) * covShift (U_EB m q E_x s) e ψ x) =
            (fun s => (fccShiftsZ e 0 : ℂ) * (Complex.exp (((q * E_x * s * (fccShiftsZ e 0 : ℝ) : ℝ) : ℂ) * Complex.I) *
              (U_magB m x e * ψ (x + fccShiftVec e)))) := funext fun s => by
          simp [covShift, U_EB, mul_assoc]
        rw [hfn]
        convert hmul using 1
        unfold covShift U_EB; push_cast; ring
      have hsum := (HasDerivAt.sum fun e (_ : e ∈ Finset.univ) => hterm e).const_mul (-Complex.I / 2)
      have hfnV : (fun s => V_x_FCC (U_EB m q E_x s) ψ x) =
          (fun s => (-Complex.I / 2) * (∑ e : Fin 12, fun s' => (fccShiftsZ e 0 : ℂ) * covShift (U_EB m q E_x s') e ψ x) s) :=
        funext fun s => by simp [V_x_FCC, Finset.sum_apply]
      rw [hfnV]
      convert hsum using 1
      unfold K_x_FCC
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hI : (-Complex.I / 2) * Complex.I = 1 / 2 := by
        calc (-Complex.I / 2) * Complex.I = -(Complex.I * Complex.I) / 2 := by ring
          _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
      calc (((q * E_x : ℝ) : ℂ) * ((1 / 2 : ℂ) * (((fccShiftsZ e 0 ^ 2 : ℤ) : ℂ) * covShift (U_EB m q E_x t) e ψ x)))
          = ((-Complex.I / 2) * Complex.I) * ((q * E_x : ℝ) : ℂ) * ((fccShiftsZ e 0 ^ 2 : ℤ) : ℂ) * covShift (U_EB m q E_x t) e ψ x := by
              rw [hI]; ring
        _ = (-Complex.I / 2) * (((q * E_x : ℝ) : ℂ) * Complex.I * ((fccShiftsZ e 0 ^ 2 : ℤ) : ℂ) * covShift (U_EB m q E_x t) e ψ x) := by ring

/-! ## §3b Full `6D` Symplectic Boris Pusher (`CRY-107` / `MAT-032`) -/

/-- Exact `3 x 3` Cayley `SO(3)` rotation matrix `R(tVec)` of the Boris magnetic half-angle step. -/
noncomputable def cayleyRot (tVec : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d : ℝ := 1 + dot3R tVec tVec
  let tx := tVec 0; let ty := tVec 1; let tz := tVec 2
  !![(1 + tx ^ 2 - ty ^ 2 - tz ^ 2) / d, (2 * tx * ty + 2 * tz) / d, (2 * tx * tz - 2 * ty) / d;
     (2 * tx * ty - 2 * tz) / d, (1 - tx ^ 2 + ty ^ 2 - tz ^ 2) / d, (2 * ty * tz + 2 * tx) / d;
     (2 * tx * tz + 2 * ty) / d, (2 * ty * tz - 2 * tx) / d, (1 - tx ^ 2 - ty ^ 2 + tz ^ 2) / d]

/-- Full `6D` phase-space time-centered Boris step `(x', v') = (x + (dt/2)(v + v'), borisStep q m dt E B v)`. -/
noncomputable def borisFullStep (q m dt : ℝ) (E B : Fin 3 → ℝ)
    (xv : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let vNext := borisStep q m dt E B xv.2
  (fun i => xv.1 i + (dt / 2) * (xv.2 i + vNext i), vNext)

/-- Exact `6 x 6` block Jacobian `[[I_3, (dt/2)(I_3 + R)], [0, R]]` on `Fin 3 ⊕ Fin 3`. -/
noncomputable def borisJacobian6 (q m dt : ℝ) (B : Fin 3 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  let R := cayleyRot (fun i => (q * dt / (2 * m)) * B i)
  Matrix.fromBlocks 1 ((dt / 2 : ℝ) • (1 + R)) 0 R

/-- Packed `Fin 6 → ℝ` version of `borisFullStep` for Frechet derivative `HasFDerivAt`. -/
noncomputable def borisFullStep6 (q m dt : ℝ) (E B : Fin 3 → ℝ) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let xv := borisFullStep q m dt E B
    (fun i => z (finSumFinEquiv (m := 3) (n := 3) (Sum.inl i)),
     fun i => z (finSumFinEquiv (m := 3) (n := 3) (Sum.inr i)))
  fun k => match (finSumFinEquiv (m := 3) (n := 3)).symm k with
    | Sum.inl i => xv.1 i
    | Sum.inr i => xv.2 i

/-- Guiding center `(x_c)` for uniform `B = ![0, 0, Bz]` cyclotron motion. -/
noncomputable def guidingCenterZ (q m Bz : ℝ) (xv : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  ![xv.1 0 + (m / (q * Bz)) * xv.2 1, xv.1 1 - (m / (q * Bz)) * xv.2 0, xv.1 2]

/-- Exact `E × B` drift velocity `(E × B) / ||B||^2`. -/
noncomputable def vDriftEB (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / dot3R B B) • cross3 E B

private lemma one_add_dot3R_pos (u : Fin 3 → ℝ) : 0 < 1 + dot3R u u := by
  unfold dot3R; simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma cayleyRot_SO3 (tVec : Fin 3 → ℝ) :
    (cayleyRot tVec)ᵀ * cayleyRot tVec = 1 ∧
    cayleyRot tVec * (cayleyRot tVec)ᵀ = 1 ∧
    (cayleyRot tVec).det = 1 := by
  have hd : 1 + dot3R tVec tVec ≠ 0 := (one_add_dot3R_pos tVec).ne'
  have hd' : 1 + (tVec 0 * tVec 0 + tVec 1 * tVec 1 + tVec 2 * tVec 2) ≠ 0 := by
    simpa [dot3R, Fin.sum_univ_three] using hd
  have hL : (cayleyRot tVec)ᵀ * cayleyRot tVec = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cayleyRot, Matrix.mul_apply, Fin.sum_univ_three, dot3R] <;>
      field_simp [hd'] <;> ring
  have hR : cayleyRot tVec * (cayleyRot tVec)ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cayleyRot, Matrix.mul_apply, Fin.sum_univ_three, dot3R] <;>
      field_simp [hd'] <;> ring
  have hdet : (cayleyRot tVec).det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [cayleyRot, dot3R, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hd']
    ring
  exact ⟨hL, hR, hdet⟩

private lemma borisStep_eq_cayleyRot (q m dt : ℝ) (E B v : Fin 3 → ℝ) :
    let α := q * dt / (2 * m)
    let tVec := fun i => α * B i
    borisStep q m dt E B v = cayleyRot tVec *ᵥ (v + α • E) + α • E := by
  intro α tVec
  have hd : 1 + dot3R tVec tVec ≠ 0 := (one_add_dot3R_pos tVec).ne'
  have hd' : 1 + (α * B 0 * (α * B 0) + α * B 1 * (α * B 1) + α * B 2 * (α * B 2)) ≠ 0 := by
    simpa [dot3R, Fin.sum_univ_three, tVec] using hd
  ext i; fin_cases i <;>
    simp [borisStep, cayleyRot, cross3, dot3R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, tVec] <;>
    field_simp [hd'] <;> ring

private lemma borisStep_rev_involution (q m dt : ℝ) (E B v : Fin 3 → ℝ) :
    borisStep q m (-dt) E B (borisStep q m dt E B v) = v ∧
    borisStep q m dt E (-B) (-(borisStep q m dt E B v)) = -v := by
  set α := q * dt / (2 * m)
  set tVec : Fin 3 → ℝ := fun i => α * B i
  have hR := cayleyRot_SO3 tVec
  have hneg : cayleyRot (-tVec) = (cayleyRot tVec)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cayleyRot, dot3R, Fin.sum_univ_three] <;> ring
  have h1 : borisStep q m (-dt) E B (borisStep q m dt E B v) = v := by
    rw [borisStep_eq_cayleyRot q m dt E B v, borisStep_eq_cayleyRot q m (-dt) E B _]
    have hα_neg : q * (-dt) / (2 * m) = -α := by ring
    have ht_neg : (fun i => (q * (-dt) / (2 * m)) * B i) = -tVec := by
      ext i; simp only [Pi.neg_apply, tVec]; rw [hα_neg]; ring
    rw [ht_neg, hα_neg, hneg]
    calc (cayleyRot tVec)ᵀ *ᵥ (cayleyRot tVec *ᵥ (v + α • E) + α • E + (-α) • E) + (-α) • E
        = ((cayleyRot tVec)ᵀ * cayleyRot tVec) *ᵥ (v + α • E) + (-α) • E := by
            simp [Matrix.mulVec_mulVec]
      _ = v := by rw [hR.1, Matrix.one_mulVec]; ext i; simp
  have h2 : borisStep q m dt E (-B) (-(borisStep q m dt E B v)) = -v := by
    rw [borisStep_eq_cayleyRot q m dt E B v, borisStep_eq_cayleyRot q m dt E (-B) _]
    have ht_neg : (fun i => (q * dt / (2 * m)) * (-B) i) = -tVec := by
      ext i; simp only [Pi.neg_apply, tVec, α]; ring
    rw [ht_neg, hneg]
    calc (cayleyRot tVec)ᵀ *ᵥ (-(cayleyRot tVec *ᵥ (v + α • E) + α • E) + α • E) + α • E
        = (cayleyRot tVec)ᵀ *ᵥ (-(cayleyRot tVec *ᵥ (v + α • E))) + α • E := by
            congr 2; ext i; simp
      _ = -(((cayleyRot tVec)ᵀ * cayleyRot tVec) *ᵥ (v + α • E)) + α • E := by
            rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      _ = -v := by rw [hR.1, Matrix.one_mulVec]; ext i; simp
  exact ⟨h1, h2⟩

/-- **Full `6D` Symplectic Boris Integrator, Cyclotron Orbit, and `E × B` Drift Theorem (`CRY-107` / `MAT-032`, `shape, not a result`):**
1. Exact `SO(3)` Cayley factorization `borisStep = R(tVec)(v + α E) + α E` with `Rᵀ R = 1 = R Rᵀ` and `det R = 1`.
2. Exact `6 x 6` Liouville volume preservation `borisJacobian6.det = 1` (and `det = 1` on `Fin 6 → ℝ` via `HasFDerivAt`).
3. Exact BOTH time-reversibilities of `borisFullStep`: backward `dt ↦ -dt` AND physical `(x, v, B) ↦ (x, -v, -B)` with arbitrary `E ≠ 0`.
4. Exact discrete cyclotron orbit for `E = 0, B = ![0, 0, Bz], v0 2 = 0`: speed, guiding center `guidingCenterZ`,
   and exact `dt`-independent radius squared `(m / (q Bz))^2 * ||v0||^2` are invariant across ALL `n : ℕ` steps.
5. Exact `E × B` drift fixed point: when `E · B = 0` and `||B||^2 ≠ 0`, `lorentzForce q E B (vDriftEB E B) = 0`
   and `borisStep q m dt E B (vDriftEB E B) = vDriftEB E B`. -/
theorem Boris6D_Symplectic_TimeReversible_Cyclotron_And_ExBDrift :
    (∀ tVec : Fin 3 → ℝ,
      (cayleyRot tVec)ᵀ * cayleyRot tVec = 1 ∧ cayleyRot tVec * (cayleyRot tVec)ᵀ = 1 ∧ (cayleyRot tVec).det = 1) ∧
    (∀ (q m dt : ℝ) (E B : Fin 3 → ℝ) (z : Fin 6 → ℝ),
      let J6 := (borisJacobian6 q m dt B).reindex finSumFinEquiv finSumFinEquiv
      (borisJacobian6 q m dt B).det = 1 ∧ J6.det = 1 ∧
      HasFDerivAt (borisFullStep6 q m dt E B) ((Matrix.toLin' J6).toContinuousLinearMap) z ∧
      LinearMap.det (Matrix.toLin' J6) = 1) ∧
    (∀ (q m dt : ℝ) (E B x v : Fin 3 → ℝ),
      borisFullStep q m (-dt) E B (borisFullStep q m dt E B (x, v)) = (x, v) ∧
      (let x1v1 := borisFullStep q m dt E B (x, v)
       let back := borisFullStep q m dt E (-B) (x1v1.1, -x1v1.2)
       (back.1, -back.2) = (x, v))) ∧
    (∀ (q m dt Bz : ℝ) (x0 v0 : Fin 3 → ℝ),
      q ≠ 0 → m ≠ 0 → Bz ≠ 0 → v0 2 = 0 →
      ∀ n : ℕ,
        let xvn := (borisFullStep q m dt 0 ![0, 0, Bz])^[n] (x0, v0)
        dot3R xvn.2 xvn.2 = dot3R v0 v0 ∧
        xvn.2 2 = 0 ∧
        guidingCenterZ q m Bz xvn = guidingCenterZ q m Bz (x0, v0) ∧
        dot3R (xvn.1 - guidingCenterZ q m Bz (x0, v0)) (xvn.1 - guidingCenterZ q m Bz (x0, v0)) =
          (m / (q * Bz)) ^ 2 * dot3R v0 v0) ∧
    (∀ (q m dt : ℝ) (E B : Fin 3 → ℝ),
      dot3R E B = 0 → dot3R B B ≠ 0 →
      lorentzForce q E B (vDriftEB E B) = 0 ∧
      borisStep q m dt E B (vDriftEB E B) = vDriftEB E B) := by
  refine ⟨cayleyRot_SO3, ?_, ?_, ?_, ?_⟩
  · intro q m dt E B z
    let J6 := (borisJacobian6 q m dt B).reindex finSumFinEquiv finSumFinEquiv
    have hdetJ : (borisJacobian6 q m dt B).det = 1 := by
      unfold borisJacobian6
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, (cayleyRot_SO3 _).2.2]
    have hdetJ6 : J6.det = 1 := by
      dsimp only [J6]
      rw [Matrix.det_reindex_self, hdetJ]
    have hdetLin : LinearMap.det (Matrix.toLin' J6) = 1 := by
      rw [LinearMap.det_toLin', hdetJ6]
    let α := q * dt / (2 * m)
    let R := cayleyRot (fun i => α * B i)
    let c6 : Fin 6 → ℝ := fun k => match (finSumFinEquiv (m := 3) (n := 3)).symm k with
      | Sum.inl i => ((dt * α / 2) • (R *ᵥ E + E)) i
      | Sum.inr i => (α • (R *ᵥ E + E)) i
    have haff : borisFullStep6 q m dt E B = fun w => ((Matrix.toLin' J6).toContinuousLinearMap) w + c6 := by
      funext w; ext k
      simp only [borisFullStep6, borisFullStep, borisStep_eq_cayleyRot, Pi.add_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      have hv_next : ∀ i : Fin 3,
          (R *ᵥ ((fun j => w (finSumFinEquiv (m := 3) (n := 3) (Sum.inr j))) + α • E) + α • E) i =
          (R *ᵥ (fun j => w (finSumFinEquiv (m := 3) (n := 3) (Sum.inr j)))) i + (α • (R *ᵥ E + E)) i := by
        intro i; simp [Matrix.mulVec_add, Matrix.mulVec_smul]; ring
      have hlin_k : (J6 *ᵥ w) k =
          match (finSumFinEquiv (m := 3) (n := 3)).symm k with
          | Sum.inl i => w (finSumFinEquiv (m := 3) (n := 3) (Sum.inl i)) +
              (dt / 2) * ((fun j => w (finSumFinEquiv (m := 3) (n := 3) (Sum.inr j))) i +
                (R *ᵥ (fun j => w (finSumFinEquiv (m := 3) (n := 3) (Sum.inr j)))) i)
          | Sum.inr i => (R *ᵥ (fun j => w (finSumFinEquiv (m := 3) (n := 3) (Sum.inr j)))) i := by
        have hsum_split : (J6 *ᵥ w) k =
            ∑ p : Fin 3 ⊕ Fin 3, borisJacobian6 q m dt B ((finSumFinEquiv (m := 3) (n := 3)).symm k) p *
              w (finSumFinEquiv (m := 3) (n := 3) p) := by
          simp only [Matrix.mulVec, dotProduct, J6, Matrix.reindex_apply, Equiv.symm_apply_apply]
          exact (Fintype.sum_equiv (finSumFinEquiv (m := 3) (n := 3)) _ _ fun _ => rfl).symm
        rw [hsum_split, Fintype.sum_sum_type]
        cases hk : (finSumFinEquiv (m := 3) (n := 3)).symm k with
        | inl i =>
          simp only [borisJacobian6, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          congr 1
          simp only [Matrix.mulVec, dotProduct, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          · refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [R, α]; ring
        | inr i =>
          simp only [borisJacobian6, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
          rfl
      rw [hlin_k]
      cases hk : (finSumFinEquiv (m := 3) (n := 3)).symm k with
      | inl i =>
        simp only [c6, hk]
        have hvn : ((cayleyRot fun j => q * dt / (2 * m) * B j) *ᵥ
            ((fun j => w (finSumFinEquiv (m := 3) (n := 3) (Sum.inr j))) + (q * dt / (2 * m)) • E)) i +
            ((q * dt / (2 * m)) • E) i =
            (R *ᵥ (fun j => w (finSumFinEquiv (m := 3) (n := 3) (Sum.inr j)))) i + (α • (R *ᵥ E + E)) i :=
          hv_next i
        rw [hvn]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      | inr i =>
        simp only [c6, hk]
        exact hv_next i
    have hfd : HasFDerivAt (borisFullStep6 q m dt E B) ((Matrix.toLin' J6).toContinuousLinearMap) z := by
      rw [haff]
      exact (Matrix.toLin' J6).toContinuousLinearMap.hasFDerivAt.add_const c6
    exact ⟨hdetJ, hdetJ6, hfd, hdetLin⟩
  · intro q m dt E B x v
    obtain ⟨hv1, hv2⟩ := borisStep_rev_involution q m dt E B v
    refine ⟨?_, ?_⟩
    · ext <;> simp [borisFullStep, hv1]
      ring
    · ext <;> simp [borisFullStep, hv2]
      ring
  · intro q m dt Bz x0 v0 hq hm hBz hv0z n
    have hstep1 : ∀ (x v : Fin 3 → ℝ), v 2 = 0 →
        let xv1 := borisFullStep q m dt 0 ![0, 0, Bz] (x, v)
        dot3R xv1.2 xv1.2 = dot3R v v ∧
        xv1.2 2 = 0 ∧
        guidingCenterZ q m Bz xv1 = guidingCenterZ q m Bz (x, v) := by
      intro x v hvz
      set ωc : ℝ := q * dt * Bz / (2 * m)
      have hd : 1 + ωc ^ 2 ≠ 0 := by positivity
      have hω_eq : (q * dt / (2 * m)) * Bz = ωc := by dsimp only [ωc]; ring
      have hvnext : borisStep q m dt 0 ![0, 0, Bz] v =
          ![((1 - ωc ^ 2) / (1 + ωc ^ 2)) * v 0 + (2 * ωc / (1 + ωc ^ 2)) * v 1,
            -(2 * ωc / (1 + ωc ^ 2)) * v 0 + ((1 - ωc ^ 2) / (1 + ωc ^ 2)) * v 1,
            0] := by
        rw [borisStep_eq_cayleyRot]
        have ht_eq : (fun i => (q * dt / (2 * m)) * (![0, 0, Bz] : Fin 3 → ℝ) i) = ![0, 0, ωc] := by
          ext i; fin_cases i <;> simp [hω_eq]
        rw [ht_eq]
        ext i; fin_cases i <;>
          simp [cayleyRot, dot3R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hvz] <;>
          field_simp [hd] <;> ring
      refine ⟨?_, ?_, ?_⟩
      · simp only [borisFullStep, hvnext, dot3R, Fin.sum_univ_three, hvz, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hd]
        ring
      · simp [borisFullStep, hvnext]
      · ext i; fin_cases i <;>
          simp [borisFullStep, guidingCenterZ, hvnext, ωc, hvz] <;>
          field_simp [hd, hq, hm, hBz] <;> ring
    have hind : ∀ k : ℕ,
        let xvk := (borisFullStep q m dt 0 ![0, 0, Bz])^[k] (x0, v0)
        dot3R xvk.2 xvk.2 = dot3R v0 v0 ∧
        xvk.2 2 = 0 ∧
        guidingCenterZ q m Bz xvk = guidingCenterZ q m Bz (x0, v0) := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hv0z, rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨ih_s, ih_z, ih_gc⟩ := ih
        obtain ⟨hs, hz, hgc⟩ := hstep1 _ _ ih_z
        exact ⟨hs.trans ih_s, hz, hgc.trans ih_gc⟩
    obtain ⟨hs, hz, hgc⟩ := hind n
    refine ⟨hs, hz, hgc, ?_⟩
    set xvn := (borisFullStep q m dt 0 ![0, 0, Bz])^[n] (x0, v0)
    have hdiff : xvn.1 - guidingCenterZ q m Bz (x0, v0) =
        ![-(m / (q * Bz)) * xvn.2 1, (m / (q * Bz)) * xvn.2 0, 0] := by
      rw [← hgc]
      ext i; fin_cases i <;> simp [guidingCenterZ] <;> ring
    have hs' : xvn.2 0 ^ 2 + xvn.2 1 ^ 2 = v0 0 ^ 2 + v0 1 ^ 2 := by
      simpa [dot3R, Fin.sum_univ_three, hz, hv0z, sq] using hs
    rw [hdiff]
    simp only [dot3R, Fin.sum_univ_three, hv0z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (m / (q * Bz)) ^ 2 * hs'
  · intro q m dt E B hEB hB2
    have hdot : E 0 * B 0 + E 1 * B 1 + E 2 * B 2 = 0 := by
      simpa [dot3R, Fin.sum_univ_three] using hEB
    have hcross_EB_B : ∀ i : Fin 3, cross3 (cross3 E B) B i = -(dot3R B B) * E i := by
      intro i
      fin_cases i <;> simp [cross3, dot3R, Fin.sum_univ_three]
      · linear_combination B 0 * hdot
      · linear_combination B 1 * hdot
      · linear_combination B 2 * hdot
    have hcross_vB : ∀ i : Fin 3, cross3 (vDriftEB E B) B i = -E i := by
      intro i
      have hscale : cross3 (vDriftEB E B) B i = (1 / dot3R B B) * cross3 (cross3 E B) B i := by
        fin_cases i <;> simp [vDriftEB, cross3] <;> ring
      rw [hscale, hcross_EB_B i]
      calc (1 / dot3R B B) * (-(dot3R B B) * E i) = -(dot3R B B / dot3R B B) * E i := by ring
        _ = -E i := by rw [div_self hB2]; ring
    have hcross_EB_v : ∀ i : Fin 3, cross3 E B i = dot3R B B * vDriftEB E B i := by
      intro i
      simp only [vDriftEB, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_one_div, div_self hB2, one_mul]
    have hL : lorentzForce q E B (vDriftEB E B) = 0 := by
      ext i
      simp [lorentzForce, hcross_vB i]
    have hB_next : borisStep q m dt E B (vDriftEB E B) = vDriftEB E B := by
      set α := q * dt / (2 * m)
      set v := vDriftEB E B
      set vMinus : Fin 3 → ℝ := fun i => v i + α * E i
      set tVec : Fin 3 → ℝ := fun i => α * B i
      set sScale : ℝ := 2 / (1 + dot3R tVec tVec)
      set sVec : Fin 3 → ℝ := fun i => sScale * tVec i
      set vPrime : Fin 3 → ℝ := fun i => vMinus i + cross3 vMinus tVec i
      have hd : 1 + dot3R tVec tVec ≠ 0 := (one_add_dot3R_pos tVec).ne'
      have ht2 : dot3R tVec tVec = α ^ 2 * dot3R B B := by
        simp [tVec, dot3R, Fin.sum_univ_three]; ring
      have hvPrime : ∀ i : Fin 3, vPrime i = (1 + dot3R tVec tVec) * v i := by
        intro i
        have hcv : cross3 vMinus tVec i = α * cross3 v B i + α ^ 2 * cross3 E B i := by
          fin_cases i <;> simp [vMinus, tVec, cross3] <;> ring
        dsimp only [vPrime, vMinus]
        rw [hcv, hcross_vB i, hcross_EB_v i, ht2]
        ring
      have hvPrime_fn : vPrime = fun i => (1 + dot3R tVec tVec) * v i := funext hvPrime
      have hc2 : ∀ i : Fin 3, cross3 vPrime sVec i = -(2 * α * E i) := by
        intro i
        have hcs : cross3 vPrime sVec i = ((1 + dot3R tVec tVec) * sScale * α) * cross3 v B i := by
          rw [hvPrime_fn]
          fin_cases i <;> simp [sVec, tVec, cross3] <;> ring
        rw [hcs, hcross_vB i]
        dsimp only [sScale]
        calc ((1 + dot3R tVec tVec) * (2 / (1 + dot3R tVec tVec)) * α) * (-E i)
            = (((1 + dot3R tVec tVec) / (1 + dot3R tVec tVec)) * (2 * α)) * (-E i) := by ring
          _ = -(2 * α * E i) := by rw [div_self hd, one_mul]; ring
      ext i
      show (v i + α * E i + cross3 vPrime sVec i) + α * E i = v i
      rw [hc2 i]
      ring
    exact ⟨hL, hB_next⟩


/-- **Headline Wave 7 Lorentz Force Theorem (`CRY-107` / `MAT-032`, `shape, not a result`):**
Combines the `FCC12` periodic Peierls magnetic flux commutator (`U_magB`, uniform triangle holonomy,
gauge covariance, self-adjointness, exact `(-i)[covHop, V_x]` force operator with nonzero two-site
witness, and static/time-dependent lattice electric acceleration) with the exact `6D` symplectic,
time-reversible Boris integrator (`SO(3)` Cayley rotation, `det = 1` Jacobian, exact `dt`-independent
cyclotron orbit radius, and `E x B` drift fixed point). -/
theorem LorentzForce_FCC12PeierlsFluxCommutator_GaugeCovariance_And_Full6DBorisCyclotron :
    ((∀ m : ZMod 12, IsU1Conn (U_magB m) ∧
        (∀ (x : FCC12) (e1 e2 e3 : Fin 12), IsFccTri e1 e2 e3 →
          triHol (U_magB m) x e1 e2 e3 = phase12 (m * (triAreaZ e1 e2 : ZMod 12)))) ∧
      (∀ x : FCC12, triHol (U_magB 1) x 0 8 11 = phase12 (-1) ∧ triHol (U_magB 1) x 0 8 11 ≠ 1) ∧
      (∀ (g : FCC12 → ℂ), (∀ x, ‖g x‖ = 1) → ∀ (U : FCC12 → Fin 12 → ℂ), IsU1Conn U →
        ∀ (ψ φ : FCC12 → ℂ) (x : FCC12),
          V_x_FCC (gaugeAct g U) (fun y => g y * ψ y) x = g x * V_x_FCC U ψ x ∧
          V_y_FCC (gaugeAct g U) (fun y => g y * ψ y) x = g x * V_y_FCC U ψ x ∧
          cInner φ (V_x_FCC U ψ) = cInner (V_x_FCC U φ) ψ ∧
          cInner φ (V_y_FCC U ψ) = cInner (V_y_FCC U φ) ψ ∧
          Complex.I * (covHop (gaugeAct g U) (V_x_FCC (gaugeAct g U) (fun y => g y * ψ y)) x -
            V_x_FCC (gaugeAct g U) (covHop (gaugeAct g U) (fun y => g y * ψ y)) x) =
            g x * (Complex.I * (covHop U (V_x_FCC U ψ) x - V_x_FCC U (covHop U ψ) x)) ∧
          (∀ lam : ℂ, (∀ y, covHop U ψ y = lam * ψ y) →
            cInner ψ (fun y => Complex.I * (covHop U (V_x_FCC U ψ) y - V_x_FCC U (covHop U ψ) y)) = 0)) ∧
      (∀ ψ : FCC12 → ℂ,
        (∀ x, V_x_FCC (U_magB 0) (V_y_FCC (U_magB 0) ψ) x - V_y_FCC (U_magB 0) (V_x_FCC (U_magB 0) ψ) x = 0) ∧
        (∀ x, Complex.I * (covHop (U_magB 0) (V_x_FCC (U_magB 0) ψ) x -
          V_x_FCC (U_magB 0) (covHop (U_magB 0) ψ) x) = 0)) ∧
      (V_x_FCC (U_magB 1) (V_y_FCC (U_magB 1) (Pi.single 0 1)) (fccShiftVec 4) -
        V_y_FCC (U_magB 1) (V_x_FCC (U_magB 1) (Pi.single 0 1)) (fccShiftVec 4) = Complex.I / 2) ∧
      (∀ (m : ZMod 12) (ψ : FCC12 → ℂ) (x : FCC12),
        (-Complex.I) * (covHop (U_magB m) (V_x_FCC (U_magB m) ψ) x -
          V_x_FCC (U_magB m) (covHop (U_magB m) ψ) x) =
          Real.sin (2 * Real.pi * (m.val : ℝ) / 12) *
            (4 * V_y_FCC (U_magB m) ψ x + 4 * V_y_yz_FCC (U_magB m) ψ x) +
          peierlsCurv2Hop_x m ψ x) ∧
      (let ψ_p : FCC12 → ℂ := Pi.single 0 1 + Complex.I • Pi.single (fccShiftVec 4) 1
       (cInner ψ_p (V_y_FCC (U_magB 1) ψ_p)).re = 1 ∧
       (cInner ψ_p (fun x => (-Complex.I) * (covHop (U_magB 1) (V_x_FCC (U_magB 1) ψ_p) x -
         V_x_FCC (U_magB 1) (covHop (U_magB 1) ψ_p) x))).re = 4) ∧
      (∀ (U : FCC12 → Fin 12 → ℂ) (E0 : ℝ) (ψ : FCC12 → ℂ) (x : FCC12),
        1 ≤ (x.1 0).val → (x.1 0).val ≤ 10 →
        Complex.I * (V_elec_FCC E0 (V_x_FCC U ψ) x - V_x_FCC U (V_elec_FCC E0 ψ) x) =
          (E0 : ℂ) * K_x_FCC U ψ x) ∧
      (∀ (m : ZMod 12) (q E_x t : ℝ) (ψ : FCC12 → ℂ) (x : FCC12),
        IsU1Conn (U_EB m q E_x t) ∧
        HasDerivAt (fun s => V_x_FCC (U_EB m q E_x s) ψ x)
          (((q * E_x : ℝ) : ℂ) * K_x_FCC (U_EB m q E_x t) ψ x) t)) ∧
    ((∀ tVec : Fin 3 → ℝ,
        (cayleyRot tVec)ᵀ * cayleyRot tVec = 1 ∧ cayleyRot tVec * (cayleyRot tVec)ᵀ = 1 ∧ (cayleyRot tVec).det = 1) ∧
      (∀ (q m dt : ℝ) (E B : Fin 3 → ℝ) (z : Fin 6 → ℝ),
        let J6 := (borisJacobian6 q m dt B).reindex finSumFinEquiv finSumFinEquiv
        (borisJacobian6 q m dt B).det = 1 ∧ J6.det = 1 ∧
        HasFDerivAt (borisFullStep6 q m dt E B) ((Matrix.toLin' J6).toContinuousLinearMap) z ∧
        LinearMap.det (Matrix.toLin' J6) = 1) ∧
      (∀ (q m dt : ℝ) (E B x v : Fin 3 → ℝ),
        borisFullStep q m (-dt) E B (borisFullStep q m dt E B (x, v)) = (x, v) ∧
        (let x1v1 := borisFullStep q m dt E B (x, v)
         let back := borisFullStep q m dt E (-B) (x1v1.1, -x1v1.2)
         (back.1, -back.2) = (x, v))) ∧
      (∀ (q m dt Bz : ℝ) (x0 v0 : Fin 3 → ℝ),
        q ≠ 0 → m ≠ 0 → Bz ≠ 0 → v0 2 = 0 →
        ∀ n : ℕ,
          let xvn := (borisFullStep q m dt 0 ![0, 0, Bz])^[n] (x0, v0)
          dot3R xvn.2 xvn.2 = dot3R v0 v0 ∧
          xvn.2 2 = 0 ∧
          guidingCenterZ q m Bz xvn = guidingCenterZ q m Bz (x0, v0) ∧
          dot3R (xvn.1 - guidingCenterZ q m Bz (x0, v0)) (xvn.1 - guidingCenterZ q m Bz (x0, v0)) =
            (m / (q * Bz)) ^ 2 * dot3R v0 v0) ∧
      (∀ (q m dt : ℝ) (E B : Fin 3 → ℝ),
        dot3R E B = 0 → dot3R B B ≠ 0 →
        lorentzForce q E B (vDriftEB E B) = 0 ∧
        borisStep q m dt E B (vDriftEB E B) = vDriftEB E B)) :=
  ⟨FCC12_Peierls_LorentzForce_And_ElectricAcceleration,
   Boris6D_Symplectic_TimeReversible_Cyclotron_And_ExBDrift⟩

end Reached.LorentzForce

#print axioms Reached.LorentzForce.LorentzForce_FCC12PeierlsFluxCommutator_GaugeCovariance_And_Full6DBorisCyclotron
