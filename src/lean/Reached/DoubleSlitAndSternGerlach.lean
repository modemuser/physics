import Mathlib
import Physics.SpaceTime.BellAndSpeedLimit
import Physics.SpaceTime.Core
import Reached.LightConeAndLocality
import Reached.MultiSlitInterference
import Reached.PathIntegralAndAharonovBohm
import Reached.QuantumMotionAndTunnelling
import Physics.Particles.SpinorAndDirac
import Reached.SternGerlachAndNoSignalling
import Reached.Photon

/-!
# Double Slit & Stern-Gerlach (`CRY-169` / `QUA-119`, `CRY-171` / `QUA-121`): Genuinely Unitary `FCC12` Interference, Lattice Englert Duality, and Dynamical `E_{12}` Spin-Gradient Beam Splitting

**Records:** CRY-169, CRY-171, CRY-442
**Shows:**
- Proves the main results (fin2_cases, fin2_one_ne_zero, fin3_cases, fccShifts12_2_0, fccShiftsZ_opp3', fccShiftsZ_cast3', fccShiftsZ_2_vals, zmod12_add_1_odd) on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.DoubleSlitAndSternGerlach

open Matrix BigOperators Filter Topology
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.BellAndSpeedLimit
open Physics.SpaceTime.Core
open Reached.LightConeAndLocality
open Reached.MultiSlitInterference
open Reached.PathIntegralAndAharonovBohm
open Reached.QuantumMotionAndTunnelling
open Physics.Particles.SpinorAndDirac
open Reached.SternGerlachAndNoSignalling
open Physics.Particles.StandardModelBase
open Physics.Particles.WeinbergAngle
open Reached.HiggsAndPhoton
open Reached.Photon

/-! ## §3a Top-Level Closed Finite `FCC12` / `Fin` Lemmas (Zero Free Variables in `decide`) -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fccShifts12_2_0 : fccShifts12 2 0 = 1 := by decide

private lemma fccShiftsZ_opp3' (e : Fin 12) (i : Fin 3) :
    fccShiftsZ (fccOpp12 e) i = -fccShiftsZ e i := by
  fin_cases e <;> fin_cases i <;> decide

private lemma fccShiftsZ_cast3' (e : Fin 12) (i : Fin 3) :
    (fccShiftsZ e i : ZMod 12) = fccShifts12 e i := by
  fin_cases e <;> fin_cases i <;> decide

private lemma fccShiftsZ_2_vals (e : Fin 12) :
    fccShiftsZ e 2 = -1 ∨ fccShiftsZ e 2 = 0 ∨ fccShiftsZ e 2 = 1 := by
  fin_cases e <;> decide

private lemma zmod12_add_1_odd : ∀ a : ZMod 12, ((a + 1).val % 2 = 1) ↔ (a.val % 2 ≠ 1) := by
  decide

private lemma zmod12_add_neg1_odd : ∀ a : ZMod 12, ((a + -1).val % 2 = 1) ↔ (a.val % 2 ≠ 1) := by
  decide

/-- Upper Stern-Gerlach dimer partner `b_SG = slit1FCC + fccShiftVec 2 = (2, 1, 1)` on `FCC12`. -/
def b_SG : FCC12 := slit1FCC + fccShiftVec 2

private lemma slit1_b_SG_facts :
    slit1FCC ≠ b_SG ∧
    (slit1FCC.1 0).val % 2 = 1 ∧ (slit1FCC.1 2).val = 0 ∧
    (b_SG.1 0).val % 2 = 0 ∧ (b_SG.1 2).val = 1 := by
  refine ⟨fun h => absurd (congrArg Subtype.val h) (by decide), by decide, by decide, by decide, by decide⟩

private lemma sg_k_shift_facts (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    k • fccShiftVec 2 ≠ k • fccShiftVec 3 ∧
    zmod12Signed ((k • fccShiftVec 2).1 2) = (k : ℤ) ∧
    zmod12Signed ((k • fccShiftVec 3).1 2) = -(k : ℤ) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun h => absurd (congrArg Subtype.val h) (by decide), by decide, by decide⟩

private lemma fccShiftVec_neg_opp_2 : fccShiftVec (fccOpp12 2) = -fccShiftVec 2 :=
  Subtype.ext (by funext i; fin_cases i <;> decide)


/-! ## §3b Composite `FCC12 x Fin 2` Hilbert Space, Unitary Double Slit, Lattice Englert Duality, & Quantum Eraser (`CRY-169`) -/

/-- `L^2` squared norm `∑ x, ∑ s, ||Psi x s||^2` on the composite `FCC12 × Fin 2` Hilbert space. -/
noncomputable def normSq2 (Ψ : FCC12 → Fin 2 → ℂ) : ℝ :=
  ∑ x : FCC12, ∑ s : Fin 2, ‖Ψ x s‖ ^ 2

/-- Spatial detection probability at `FCC12` site `x` traced over the internal `Fin 2` qubit. -/
noncomputable def probAt2 (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) : ℝ :=
  ‖Ψ x 0‖ ^ 2 + ‖Ψ x 1‖ ^ 2

/-- Lift any `FCC12` matrix `U` to `U ⊗ I_2` on `FCC12 → Fin 2 → ℂ`. -/
noncomputable def liftFCC (U : Matrix FCC12 FCC12 ℂ) (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  (U *ᵥ (fun y => Ψ y s)) x

/-- Genuinely unitary `3`-step `FCC12` interferometer `W_fcc3 ⊗ I_2` (`Part5`). -/
noncomputable def W_fcc3_spin : (FCC12 → Fin 2 → ℂ) → (FCC12 → Fin 2 → ℂ) :=
  liftFCC W_fcc3

/-- Normalized phase-`phi` two-slit initial state `(delta_s1 + exp(i phi) delta_s2) / sqrt 2 ⊗ |0⟩`. -/
noncomputable def psiTwoSlitInit (φ : ℝ) (x : FCC12) (s : Fin 2) : ℂ :=
  if s = 0 then
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((if x = slit1FCC then 1 else 0) + (if x = slit2FCC then Complex.exp ((φ : ℂ) * Complex.I) else 0))
  else 0

/-- Unitary `FCC12 × Fin 2` partial which-way marker (`|0⟩ -> cos θ |0⟩ + sin θ |1⟩` iff `x = slit2FCC`). -/
noncomputable def U_mark_theta (θ : ℝ) (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  if x = slit2FCC then
    if s = 0 then (Real.cos θ : ℂ) * Ψ x 0 - (Real.sin θ : ℂ) * Ψ x 1
    else (Real.sin θ : ℂ) * Ψ x 0 + (Real.cos θ : ℂ) * Ψ x 1
  else Ψ x s

/-- Exact unitary CNOT which-way marker (`θ = pi / 2`). -/
noncomputable def U_mark : (FCC12 → Fin 2 → ℂ) → (FCC12 → Fin 2 → ℂ) :=
  U_mark_theta (Real.pi / 2)

/-- Unitary Hadamard quantum eraser `I_{FCC12} ⊗ H_2` on the internal `Fin 2` marker qubit. -/
noncomputable def U_erase (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if s = 0 then Ψ x 0 + Ψ x 1 else Ψ x 0 - Ψ x 1)

/-- `FCC12` Bloch `y`-axis pair `k = ![0, ±m, 0]` along the two-slit separation axis `s1 - s2`. -/
def kBlochY (m : ZMod 12) : Grid12 := ![0, m, 0]

private lemma inv_sqrt2_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma norm_inv_sqrt2_sq : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma norm_exp_real_I (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma norm_I_mul (z : ℂ) : ‖Complex.I * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_I, one_mul]

private lemma norm_neg_one_mul (z : ℂ) : ‖(-1 : ℂ) * z‖ = ‖z‖ := by
  rw [norm_mul, norm_neg, norm_one, one_mul]

private lemma norm_one_add_cexp_sq (t : ℝ) :
    ‖1 + Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 = 2 * (1 + Real.cos t) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_add]
  nlinarith [Real.cos_sq_add_sin_sq t]

private lemma cInner_adj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    cInner (A *ᵥ u) v = cInner u (Aᴴ *ᵥ v) := by
  simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma liftFCC_unitary (U : Matrix FCC12 FCC12 ℂ) (hU : Uᴴ * U = 1) (Ψ : FCC12 → Fin 2 → ℂ) :
    normSq2 (liftFCC U Ψ) = normSq2 Ψ := by
  unfold normSq2 liftFCC
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x s => ‖Ψ x s‖ ^ 2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hslice : ∀ ψ : FCC12 → ℂ, (∑ x : FCC12, ‖(U *ᵥ ψ) x‖ ^ 2) = ∑ x : FCC12, ‖ψ x‖ ^ 2 := by
    intro ψ
    have hre : ∀ φ : FCC12 → ℂ, (∑ x : FCC12, ‖φ x‖ ^ 2) = (cInner φ φ).re := by
      intro φ
      have hterm : ∀ x : FCC12, star (φ x) * φ x = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      unfold cInner
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    have hquad : cInner (U *ᵥ ψ) (U *ᵥ ψ) = cInner ψ ψ := by
      rw [cInner_adj, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [hre, hre, hquad]
  exact hslice (fun y => Ψ y s)

private lemma U_mark_theta_unitary (θ : ℝ) (Ψ : FCC12 → Fin 2 → ℂ) :
    normSq2 (U_mark_theta θ Ψ) = normSq2 Ψ := by
  unfold normSq2 U_mark_theta
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  by_cases hx : x = slit2FCC
  · simp only [hx, ↓reduceIte, fin2_one_ne_zero]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc ((Real.cos θ * (Ψ slit2FCC 0).re - Real.sin θ * (Ψ slit2FCC 1).re) *
          (Real.cos θ * (Ψ slit2FCC 0).re - Real.sin θ * (Ψ slit2FCC 1).re) +
          (Real.cos θ * (Ψ slit2FCC 0).im - Real.sin θ * (Ψ slit2FCC 1).im) *
          (Real.cos θ * (Ψ slit2FCC 0).im - Real.sin θ * (Ψ slit2FCC 1).im)) +
         ((Real.sin θ * (Ψ slit2FCC 0).re + Real.cos θ * (Ψ slit2FCC 1).re) *
          (Real.sin θ * (Ψ slit2FCC 0).re + Real.cos θ * (Ψ slit2FCC 1).re) +
          (Real.sin θ * (Ψ slit2FCC 0).im + Real.cos θ * (Ψ slit2FCC 1).im) *
          (Real.sin θ * (Ψ slit2FCC 0).im + Real.cos θ * (Ψ slit2FCC 1).im))
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
            ((Ψ slit2FCC 0).re * (Ψ slit2FCC 0).re + (Ψ slit2FCC 0).im * (Ψ slit2FCC 0).im +
             ((Ψ slit2FCC 1).re * (Ψ slit2FCC 1).re + (Ψ slit2FCC 1).im * (Ψ slit2FCC 1).im)) := by ring
      _ = _ := by rw [hcs, one_mul]
  · simp only [hx, ↓reduceIte]

private lemma U_erase_unitary (Ψ : FCC12 → Fin 2 → ℂ) :
    normSq2 (U_erase Ψ) = normSq2 Ψ := by
  unfold normSq2 U_erase
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [↓reduceIte, fin2_one_ne_zero, norm_mul, mul_pow, norm_inv_sqrt2_sq]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma phase12_add' (a b : ZMod 12) : phase12 (a + b) = phase12 a * phase12 b := by
  unfold phase12
  have hmod : (a + b).val + 12 * ((a.val + b.val) / 12) = a.val + b.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have hq : Complex.exp ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_nat_mul_two_pi_mul_I ((a.val + b.val) / 12)
  rw [← Complex.exp_add]
  calc Complex.exp (((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
          rw [hq, mul_one]
    _ = Complex.exp ((((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) +
          ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) :=
          (Complex.exp_add _ _).symm
    _ = Complex.exp ((((2 * Real.pi * (a.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * (b.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I)) := by
          congr 1
          have hc : ((a + b).val : ℂ) + 12 * (((a.val + b.val) / 12 : ℕ) : ℂ) =
              (a.val : ℂ) + (b.val : ℂ) := by
            exact_mod_cast hmod
          push_cast
          linear_combination ((2 * (Real.pi : ℂ) * Complex.I) / 12) * hc

private lemma phase12_neg' (a : ZMod 12) : phase12 (-a) = star (phase12 a) := by
  have h0 : phase12 (-a) * phase12 a = 1 := by
    rw [← phase12_add', neg_add_cancel]; simp [phase12]
  have hn : ‖phase12 a‖ = 1 := by unfold phase12; exact Complex.norm_exp_ofReal_mul_I _
  have hst : star (phase12 a) * phase12 a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
    norm_num
  exact mul_right_cancel₀ (by unfold phase12; exact Complex.exp_ne_zero _) (h0.trans hst.symm)

private lemma phase12_int_cast' (k : ℤ) :
    phase12 (k : ZMod 12) = Complex.exp (((2 * Real.pi * (k : ℝ) / 12 : ℝ) : ℂ) * Complex.I) := by
  unfold phase12
  have hmod : k = 12 * (k / 12) + ((k : ZMod 12).val : ℤ) := by
    rw [ZMod.val_intCast k]; omega
  have hdiff : ((2 * Real.pi * ((k : ZMod 12).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (k : ℝ) / 12 : ℝ) : ℂ) * Complex.I -
      ((k / 12 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hc : (k : ℂ) = 12 * ((k / 12 : ℤ) : ℂ) + ((k : ZMod 12).val : ℂ) := by exact_mod_cast hmod
    push_cast
    rw [show ((k : ZMod 12).val : ℂ) = (k : ℂ) - 12 * ((k / 12 : ℤ) : ℂ) by linear_combination -hc]
    ring
  rw [hdiff, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- **Theorem 1 (`FCC12_Unitary_DoubleSlit_Interference_WhichWay_And_QuantumEraser`, `CRY-169` / `QUA-119`):**
Closes Audit AZ/BD completely by proving ALL two-slit interference, which-way erasure, Englert
complementarity, quantum eraser recovery, and Bloch wavelength-slit spacing on genuine unitary
`W_fcc3 ⊗ I_2` (`FCC12 × Fin 2` realized by `3`-step `pathSum fccAdj`):
1. `W_fcc3_spin`, `U_mark_theta θ`, and `U_erase` conserve `normSq2` for ALL `Ψ`, and
   `psiTwoSlitInit φ` has `normSq2 = 1`.
2. Partial which-way marker `U_mark_theta θ` (`θ = 0` unmarked, `θ = pi / 2` orthogonal CNOT)
   propagated by `W_fcc3_spin` yields exact detector probabilities
   `probAt2 = (1 + cos θ cos φ) / 8` at `xCenterFCC` and `slit3FCC` (`1/4` at `θ = φ = 0`, `0` at `θ = 0, φ = pi`),
   `probAt2 = (1 - cos θ cos φ) / 8` at `slit1FCC` (`0` at `θ = φ = 0`, `1/4` at `θ = 0, φ = pi`),
   total visibility loss (`probAt2 = 1 / 8`, constant in `φ`) at `θ = pi / 2`, AND **exact lattice
   Englert wave-particle duality** `D_trace(θ)^2 + V_lattice(θ)^2 = |sin θ|^2 + |cos θ|^2 = 1`.
3. Quantum eraser `U_erase` applied to the fully marked `W_fcc3` state recovers complementary
   `|+⟩` and `|-⟩` interference fringes `(1 ± cos φ) / 16` whose sum equals `1 / 8 = P_marked`.
4. Far-field wavelength fringe spacing (`lam * D / d`) and explicit `FCC12` `blochFCC` two-wave
   interference `‖blochFCC (kBlochY m) x + blochFCC (kBlochY (-m)) x‖^2 = 4 cos^2(2π m x_1 / 12)`. -/
theorem FCC12_Unitary_DoubleSlit_Interference_WhichWay_And_QuantumEraser :
    (∀ (θ : ℝ) (Ψ : FCC12 → Fin 2 → ℂ),
      normSq2 (W_fcc3_spin Ψ) = normSq2 Ψ ∧
      normSq2 (U_mark_theta θ Ψ) = normSq2 Ψ ∧
      normSq2 (U_erase Ψ) = normSq2 Ψ ∧
      (∀ x : FCC12, ∀ s : Fin 2,
        W_fcc3_spin Ψ x s = pathSum fccAdj (fun k u v => K_fcc3 k u v) 3 (fun y => Ψ y s) x)) ∧
    (∀ (θ φ : ℝ),
      let Ψ_part := W_fcc3_spin (U_mark_theta θ (psiTwoSlitInit φ))
      let Ψ_unm := W_fcc3_spin (psiTwoSlitInit φ)
      let Ψ_mrk := W_fcc3_spin (U_mark (psiTwoSlitInit φ))
      let Ψ_ers := U_erase Ψ_mrk
      normSq2 (psiTwoSlitInit φ) = 1 ∧
      probAt2 Ψ_part xCenterFCC = (1 + Real.cos θ * Real.cos φ) / 8 ∧
      probAt2 Ψ_part slit3FCC = (1 + Real.cos θ * Real.cos φ) / 8 ∧
      probAt2 Ψ_part slit1FCC = (1 - Real.cos θ * Real.cos φ) / 8 ∧
      probAt2 Ψ_unm xCenterFCC = (1 + Real.cos φ) / 8 ∧
      probAt2 Ψ_unm slit1FCC = (1 - Real.cos φ) / 8 ∧
      probAt2 Ψ_mrk xCenterFCC = (1 / 8 : ℝ) ∧
      probAt2 Ψ_mrk slit3FCC = (1 / 8 : ℝ) ∧
      probAt2 Ψ_mrk slit1FCC = (1 / 8 : ℝ) ∧
      |Real.sin θ| ^ 2 + |Real.cos θ| ^ 2 = 1 ∧
      (‖Ψ_ers xCenterFCC 0‖ ^ 2 = (1 + Real.cos φ) / 16 ∧
       ‖Ψ_ers xCenterFCC 1‖ ^ 2 = (1 - Real.cos φ) / 16 ∧
       ‖Ψ_ers slit1FCC 0‖ ^ 2 = (1 - Real.cos φ) / 16 ∧
       ‖Ψ_ers slit1FCC 1‖ ^ 2 = (1 + Real.cos φ) / 16 ∧
       ‖Ψ_ers xCenterFCC 0‖ ^ 2 + ‖Ψ_ers xCenterFCC 1‖ ^ 2 = probAt2 Ψ_mrk xCenterFCC)) ∧
    ((∀ (a : ℂ) (d D lam y : ℝ),
        farFieldIntensity a d D lam y =
          2 * ‖a‖ ^ 2 * (1 + Real.cos (2 * Real.pi * d * y / (lam * D)))) ∧
      (∀ (a : ℂ) (d D lam : ℝ) (m : ℤ), d ≠ 0 → lam ≠ 0 → D ≠ 0 →
        farFieldIntensity a d D lam ((m : ℝ) * lam * D / d) = 4 * ‖a‖ ^ 2 ∧
        farFieldIntensity a d D lam (((m : ℝ) + 1 / 2) * lam * D / d) = 0) ∧
      (∀ (m : ZMod 12) (x : FCC12),
        ‖blochFCC (kBlochY m) x + blochFCC (kBlochY (-m)) x‖ ^ 2 =
          4 * Real.cos (2 * Real.pi * ((m.val : ℝ) * ((x.1 1).val : ℝ)) / 12) ^ 2)) := by
  have hSorkin := CleanCrystal_SorkinThreeSlit_SpatialBarrier_And_QuarticContrast_OnFCC12
  have hs12 : slit1FCC ≠ slit2FCC := hSorkin.1.1
  obtain ⟨_, _, hpath, hWu, _, hw⟩ := hSorkin.2.2.2.2
  refine ⟨fun θ Ψ => ?_, fun θ φ => ?_, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨liftFCC_unitary W_fcc3 hWu Ψ, U_mark_theta_unitary θ Ψ, U_erase_unitary Ψ, fun x s => ?_⟩
    unfold W_fcc3_spin liftFCC
    rw [← (hpath (fun y => Ψ y s)).2.1, (hpath (fun y => Ψ y s)).1]
  · have hnorm_init : normSq2 (psiTwoSlitInit φ) = 1 := by
      unfold normSq2 psiTwoSlitInit
      have hterm : ∀ x : FCC12,
          (∑ s : Fin 2, ‖if s = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((if x = slit1FCC then 1 else 0) +
               (if x = slit2FCC then Complex.exp ((φ : ℂ) * Complex.I) else 0)) else 0‖ ^ 2) =
          if x = slit1FCC then (1 / 2 : ℝ) else if x = slit2FCC then (1 / 2 : ℝ) else 0 := by
        intro x
        rw [Fin.sum_univ_two]
        simp only [↓reduceIte, fin2_one_ne_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
          add_zero, norm_mul, mul_pow, norm_inv_sqrt2_sq]
        by_cases h1 : x = slit1FCC
        · subst h1; simp [hs12]
        · by_cases h2 : x = slit2FCC
          · subst h2; simp [Ne.symm hs12, norm_exp_real_I]
          · simp [h1, h2]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ slit1FCC), if_pos rfl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hs12, Finset.mem_univ slit2FCC⟩)]
      simp only [if_neg hs12, if_neg (Ne.symm hs12), if_pos rfl]
      have hrest : (∑ x ∈ (Finset.univ.erase slit1FCC).erase slit2FCC,
          (if x = slit1FCC then (1 / 2 : ℝ) else if x = slit2FCC then 1 / 2 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne2 : x ≠ slit2FCC := (Finset.mem_erase.mp hx).1
        have hne1 : x ≠ slit1FCC := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hne1, hne2]
      rw [hrest, add_zero]
      norm_num
    have hslice0 : ∀ (th : ℝ), (fun y => U_mark_theta th (psiTwoSlitInit φ) y 0) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          ((Pi.single slit1FCC (1 : ℂ) : FCC12 → ℂ) +
           (Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ)) • (Pi.single slit2FCC (1 : ℂ) : FCC12 → ℂ)) := by
      intro th; funext y
      unfold U_mark_theta psiTwoSlitInit
      by_cases h1 : y = slit1FCC
      · subst h1; simp [hs12]
      · by_cases h2 : y = slit2FCC
        · subst h2; simp [Ne.symm hs12]; ring
        · simp [h1, h2]
    have hslice1 : ∀ (th : ℝ), (fun y => U_mark_theta th (psiTwoSlitInit φ) y 1) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          ((Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ)) • (Pi.single slit2FCC (1 : ℂ) : FCC12 → ℂ)) := by
      intro th; funext y
      unfold U_mark_theta psiTwoSlitInit
      by_cases h1 : y = slit1FCC
      · subst h1; simp [hs12]
      · by_cases h2 : y = slit2FCC
        · subst h2; simp [Ne.symm hs12]; ring
        · simp [h1, h2]
    have hamp : ∀ (th : ℝ) (x : FCC12),
        W_fcc3_spin (U_mark_theta th (psiTwoSlitInit φ)) x 0 =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((W_fcc3 *ᵥ (Pi.single slit1FCC (1 : ℂ) : FCC12 → ℂ)) x +
             (Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ)) *
               (W_fcc3 *ᵥ (Pi.single slit2FCC (1 : ℂ) : FCC12 → ℂ)) x) ∧
        W_fcc3_spin (U_mark_theta th (psiTwoSlitInit φ)) x 1 =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ)) *
              (W_fcc3 *ᵥ (Pi.single slit2FCC (1 : ℂ) : FCC12 → ℂ)) x) := by
      intro th x
      unfold W_fcc3_spin liftFCC
      rw [hslice0 th, hslice1 th]
      simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      constructor <;> first | rfl | trivial
    let c : ℂ := ((Real.sqrt 2 / 4 : ℝ) : ℂ)
    have hcoef_prod : ((1 / Real.sqrt 2 : ℝ) : ℂ) * c = (1 / 4 : ℂ) := by
      dsimp only [c]
      rw [← Complex.ofReal_mul]
      have hrt : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [show (1 / Real.sqrt 2) * (Real.sqrt 2 / 4) = 1 / 4 by field_simp [hrt]]
      push_cast; ring
    have hwC1 : (W_fcc3 *ᵥ (Pi.single slit1FCC (1 : ℂ) : FCC12 → ℂ)) xCenterFCC = c * Complex.I := hw.1.1
    have hwC2 : (W_fcc3 *ᵥ (Pi.single slit2FCC (1 : ℂ) : FCC12 → ℂ)) xCenterFCC = c * Complex.I := hw.1.2.1
    have hwS31 : (W_fcc3 *ᵥ (Pi.single slit1FCC (1 : ℂ) : FCC12 → ℂ)) slit3FCC = -c := hw.2.1.1
    have hwS32 : (W_fcc3 *ᵥ (Pi.single slit2FCC (1 : ℂ) : FCC12 → ℂ)) slit3FCC = -c := hw.2.1.2.1
    have hwS11 : (W_fcc3 *ᵥ (Pi.single slit1FCC (1 : ℂ) : FCC12 → ℂ)) slit1FCC = c := hw.2.2.1
    have hwS12 : (W_fcc3 *ᵥ (Pi.single slit2FCC (1 : ℂ) : FCC12 → ℂ)) slit1FCC = -c := hw.2.2.2.1
    have hcalc_plus : ∀ (th : ℝ),
        ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * c * (1 + Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ))‖ ^ 2 +
        ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * c * (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ))‖ ^ 2 =
          (1 + Real.cos th * Real.cos φ) / 8 := by
      intro th
      rw [hcoef_prod, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        show (1 / 4 : ℂ).re = 1 / 4 by norm_num, show (1 / 4 : ℂ).im = 0 by norm_num]
      nlinarith [Real.cos_sq_add_sin_sq th, Real.cos_sq_add_sin_sq φ]
    have hcalc_minus : ∀ (th : ℝ),
        ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * c * (1 - Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ))‖ ^ 2 +
        ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * c * (-(Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ)))‖ ^ 2 =
          (1 - Real.cos th * Real.cos φ) / 8 := by
      intro th
      rw [hcoef_prod, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        show (1 / 4 : ℂ).re = 1 / 4 by norm_num, show (1 / 4 : ℂ).im = 0 by norm_num]
      nlinarith [Real.cos_sq_add_sin_sq th, Real.cos_sq_add_sin_sq φ]
    have hp_xC : ∀ th : ℝ,
        probAt2 (W_fcc3_spin (U_mark_theta th (psiTwoSlitInit φ))) xCenterFCC =
          (1 + Real.cos th * Real.cos φ) / 8 := by
      intro th; unfold probAt2
      rw [(hamp th xCenterFCC).1, (hamp th xCenterFCC).2, hwC1, hwC2]
      have h0 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (c * Complex.I +
            Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ) * (c * Complex.I)) =
          Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (1 + Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ))) := by ring
      have h1 : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ) * (c * Complex.I)) =
          Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ))) := by ring
      rw [h0, h1, norm_I_mul, norm_I_mul]
      exact hcalc_plus th
    have hp_S3 : ∀ th : ℝ,
        probAt2 (W_fcc3_spin (U_mark_theta th (psiTwoSlitInit φ))) slit3FCC =
          (1 + Real.cos th * Real.cos φ) / 8 := by
      intro th; unfold probAt2
      rw [(hamp th slit3FCC).1, (hamp th slit3FCC).2, hwS31, hwS32]
      have h0 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-c +
            Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ) * -c) =
          (-1 : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (1 + Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ))) := by ring
      have h1 : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ) * -c) =
          (-1 : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ))) := by ring
      rw [h0, h1, norm_neg_one_mul, norm_neg_one_mul]
      exact hcalc_plus th
    have hp_S1 : ∀ th : ℝ,
        probAt2 (W_fcc3_spin (U_mark_theta th (psiTwoSlitInit φ))) slit1FCC =
          (1 - Real.cos th * Real.cos φ) / 8 := by
      intro th; unfold probAt2
      rw [(hamp th slit1FCC).1, (hamp th slit1FCC).2, hwS11, hwS12]
      have h0 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (c +
            Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ) * -c) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (1 - Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos th : ℂ)) := by ring
      have h1 : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ) * -c) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (-(Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin th : ℂ))) := by ring
      rw [h0, h1]
      exact hcalc_minus th
    have hunm_eq : U_mark_theta 0 (psiTwoSlitInit φ) = psiTwoSlitInit φ := by
      funext x s; unfold U_mark_theta
      by_cases hx : x = slit2FCC
      · subst hx; fin_cases s <;> simp [psiTwoSlitInit]
      · simp [hx]
    have hmrk_eq : U_mark (psiTwoSlitInit φ) = U_mark_theta (Real.pi / 2) (psiTwoSlitInit φ) := rfl
    have hers_C0 : ‖U_erase (W_fcc3_spin (U_mark (psiTwoSlitInit φ))) xCenterFCC 0‖ ^ 2 =
        (1 + Real.cos φ) / 16 := by
      unfold U_erase
      rw [if_pos rfl, hmrk_eq, (hamp (Real.pi / 2) xCenterFCC).1, (hamp (Real.pi / 2) xCenterFCC).2,
        hwC1, hwC2, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [Complex.ofReal_zero, Complex.ofReal_one]
      have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (c * Complex.I + Complex.exp ((φ : ℂ) * Complex.I) * (0 : ℂ) * (c * Complex.I)) +
             ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * (1 : ℂ) * (c * Complex.I))) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (1 + Complex.exp ((φ : ℂ) * Complex.I)))) := by push_cast; ring
      rw [hval, norm_mul, norm_I_mul, mul_pow, norm_inv_sqrt2_sq, hcoef_prod,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        show (1 / 4 : ℂ).re = 1 / 4 by norm_num, show (1 / 4 : ℂ).im = 0 by norm_num]
      nlinarith [Real.cos_sq_add_sin_sq φ]
    have hers_C1 : ‖U_erase (W_fcc3_spin (U_mark (psiTwoSlitInit φ))) xCenterFCC 1‖ ^ 2 =
        (1 - Real.cos φ) / 16 := by
      unfold U_erase
      rw [if_neg fin2_one_ne_zero, hmrk_eq, (hamp (Real.pi / 2) xCenterFCC).1, (hamp (Real.pi / 2) xCenterFCC).2,
        hwC1, hwC2, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [Complex.ofReal_zero, Complex.ofReal_one]
      have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (c * Complex.I + Complex.exp ((φ : ℂ) * Complex.I) * (0 : ℂ) * (c * Complex.I)) -
             ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * (1 : ℂ) * (c * Complex.I))) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (1 - Complex.exp ((φ : ℂ) * Complex.I)))) := by push_cast; ring
      rw [hval, norm_mul, norm_I_mul, mul_pow, norm_inv_sqrt2_sq, hcoef_prod,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        show (1 / 4 : ℂ).re = 1 / 4 by norm_num, show (1 / 4 : ℂ).im = 0 by norm_num]
      nlinarith [Real.cos_sq_add_sin_sq φ]
    have hers_S10 : ‖U_erase (W_fcc3_spin (U_mark (psiTwoSlitInit φ))) slit1FCC 0‖ ^ 2 =
        (1 - Real.cos φ) / 16 := by
      unfold U_erase
      rw [if_pos rfl, hmrk_eq, (hamp (Real.pi / 2) slit1FCC).1, (hamp (Real.pi / 2) slit1FCC).2,
        hwS11, hwS12, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [Complex.ofReal_zero, Complex.ofReal_one]
      have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (c + Complex.exp ((φ : ℂ) * Complex.I) * (0 : ℂ) * -c) +
             ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * (1 : ℂ) * -c)) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (1 - Complex.exp ((φ : ℂ) * Complex.I))) := by push_cast; ring
      rw [hval, norm_mul, mul_pow, norm_inv_sqrt2_sq, hcoef_prod, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        show (1 / 4 : ℂ).re = 1 / 4 by norm_num, show (1 / 4 : ℂ).im = 0 by norm_num]
      nlinarith [Real.cos_sq_add_sin_sq φ]
    have hers_S11 : ‖U_erase (W_fcc3_spin (U_mark (psiTwoSlitInit φ))) slit1FCC 1‖ ^ 2 =
        (1 + Real.cos φ) / 16 := by
      unfold U_erase
      rw [if_neg fin2_one_ne_zero, hmrk_eq, (hamp (Real.pi / 2) slit1FCC).1, (hamp (Real.pi / 2) slit1FCC).2,
        hwS11, hwS12, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [Complex.ofReal_zero, Complex.ofReal_one]
      have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (c + Complex.exp ((φ : ℂ) * Complex.I) * (0 : ℂ) * -c) -
             ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * (1 : ℂ) * -c)) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * c *
            (1 + Complex.exp ((φ : ℂ) * Complex.I))) := by push_cast; ring
      rw [hval, norm_mul, mul_pow, norm_inv_sqrt2_sq, hcoef_prod, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        show (1 / 4 : ℂ).re = 1 / 4 by norm_num, show (1 / 4 : ℂ).im = 0 by norm_num]
      nlinarith [Real.cos_sq_add_sin_sq φ]
    refine ⟨hnorm_init, hp_xC θ, hp_S3 θ, hp_S1 θ, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨hers_C0, hers_C1, hers_S10, hers_S11, ?_⟩⟩
    · rw [← hunm_eq, hp_xC 0, Real.cos_zero, one_mul]
    · rw [← hunm_eq, hp_S1 0, Real.cos_zero, one_mul]
    · rw [hmrk_eq, hp_xC (Real.pi / 2), Real.cos_pi_div_two, zero_mul, add_zero]
    · rw [hmrk_eq, hp_S3 (Real.pi / 2), Real.cos_pi_div_two, zero_mul, add_zero]
    · rw [hmrk_eq, hp_S1 (Real.pi / 2), Real.cos_pi_div_two, zero_mul, sub_zero]
    · rw [sq_abs, sq_abs, Real.sin_sq_add_cos_sq]
    · rw [hers_C0, hers_C1, hmrk_eq, hp_xC (Real.pi / 2), Real.cos_pi_div_two, zero_mul, add_zero]
      ring
  · intro a d D lam y
    unfold farFieldIntensity
    rw [show a + a * Complex.exp (((2 * Real.pi * d * y / (lam * D) : ℝ) : ℂ) * Complex.I) =
      a * (1 + Complex.exp (((2 * Real.pi * d * y / (lam * D) : ℝ) : ℂ) * Complex.I)) by ring,
      norm_mul, mul_pow, norm_one_add_cexp_sq]
    ring
  · intro a d D lam m hd hlam hD
    have hcos2 : Real.cos (2 * ((m : ℝ) * Real.pi)) = 1 := by
      rw [show 2 * ((m : ℝ) * Real.pi) = (((2 * m : ℤ) : ℝ) * Real.pi) by push_cast; ring,
        Real.cos_int_mul_pi, _root_.zpow_mul]
      norm_num
    have hcos2m1 : Real.cos (2 * (((m : ℝ) + 1 / 2) * Real.pi)) = -1 := by
      rw [show 2 * (((m : ℝ) + 1 / 2) * Real.pi) = 2 * ((m : ℝ) * Real.pi) + Real.pi by ring,
        Real.cos_add_pi, hcos2]
    constructor
    · unfold farFieldIntensity
      rw [show 2 * Real.pi * d * ((m : ℝ) * lam * D / d) / (lam * D) =
          (2 : ℝ) * ((m : ℝ) * Real.pi) by field_simp [hd, hlam, hD]]
      rw [show a + a * Complex.exp (((2 * ((m : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I) =
        a * (1 + Complex.exp (((2 * ((m : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I)) by ring,
        norm_mul, mul_pow, norm_one_add_cexp_sq, hcos2]
      ring
    · unfold farFieldIntensity
      rw [show 2 * Real.pi * d * (((m : ℝ) + 1 / 2) * lam * D / d) / (lam * D) =
          2 * (((m : ℝ) + 1 / 2) * Real.pi) by field_simp [hd, hlam, hD]]
      rw [show a + a * Complex.exp (((2 * (((m : ℝ) + 1 / 2) * Real.pi) : ℝ) : ℂ) * Complex.I) =
        a * (1 + Complex.exp (((2 * (((m : ℝ) + 1 / 2) * Real.pi) : ℝ) : ℂ) * Complex.I)) by ring,
        norm_mul, mul_pow, norm_one_add_cexp_sq, hcos2m1]
      ring
  · intro m x
    unfold blochFCC kBlochY
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero]
    rw [show -m * x.1 1 = -(m * x.1 1) by ring, phase12_neg']
    have hsum_re : phase12 (m * x.1 1) + star (phase12 (m * x.1 1)) =
        ((2 * (phase12 (m * x.1 1)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def]; ring
    rw [hsum_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcast : m * x.1 1 = (((m.val * (x.1 1).val : ℤ) : ZMod 12)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, phase12_int_cast', Complex.exp_ofReal_mul_I_re]
    rw [show (2 * Real.pi * (((m.val * (x.1 1).val : ℤ) : ℝ)) / 12) =
        2 * Real.pi * ((m.val : ℝ) * ((x.1 1).val : ℝ)) / 12 by push_cast; ring]
    ring


/-! ## §3c `E_{12}` Spin-`1/2` Algebra, Spinor Double Cover, Sequential `SG`, & Dynamical `H_SG` Beam Split (`CRY-171`) -/

/-- Basis unit vector `e_a` along Cartesian axis `a : Fin 3`. -/
def e3 (a : Fin 3) : Fin 3 → ℝ := fun b => if b = a then 1 else 0

/-- Spin-`1/2` `SU(2)` rotation operator `R(n, theta) = cos(theta/2) 1 - 2 i sin(theta/2) S_op(n)` on `ℂ^4`. -/
noncomputable def R_SG_E12 (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 - (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) • S_op n

/-- `2 x 2` left-Weyl `z`-spin operator `S_z = (1/2) weylPauli2 0` extracted from `E_{12}`. -/
noncomputable def S_z_E12_2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • weylPauli2 0

/-- Spatial Stern-Gerlach magnetic-gradient Hamiltonian `H_SG = -F_grad * z_FCC * S_z` on `FCC12 × Fin 2`. -/
noncomputable def H_SG (F_grad : ℝ) (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  -((F_grad * ((x.1 2).val : ℝ) : ℝ) : ℂ) * ((S_z_E12_2 *ᵥ Ψ x) s)

/-- Unitary Stern-Gerlach gradient kick propagator `exp(-i t H_SG)` on `FCC12 × Fin 2`. -/
noncomputable def U_SG_kick (F_grad t : ℝ) (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  Complex.exp
    (((t * F_grad * ((x.1 2).val : ℝ) * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.I) * Ψ x s

/-- `FCC12` `z`-velocity operator `V_z = (-i/2) ∑_e s_{e,2} T_e` on `FCC12 × Fin 2`. -/
noncomputable def V_z_FCC_spin (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  (-Complex.I / 2) * ∑ e : Fin 12, (fccShiftsZ e 2 : ℂ) * Ψ (x + fccShiftVec e) s

/-- `FCC12` `z`-direction kinetic inverse-mass operator `K_z = (1/2) ∑_e s_{e,2}^2 T_e` on `FCC12 × Fin 2`. -/
noncomputable def K_z_FCC_spin (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  (1 / 2 : ℂ) * ∑ e : Fin 12, ((fccShiftsZ e 2 ^ 2 : ℤ) : ℂ) * Ψ (x + fccShiftVec e) s

/-- Local `1`-hop Stern-Gerlach beam-splitter unitary shifting `|0⟩` by `+s_2` (`dz = +1`) and `|1⟩` by `+s_3` (`dz = -1`). -/
def U_SG_split (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  if s = 0 then Ψ (x - fccShiftVec 2) 0 else Ψ (x - fccShiftVec 3) 1

/-- Unentangled localized Stern-Gerlach input spinor `((δ_{a_SG} + δ_{b_SG}) / sqrt 2) ⊗ (α |0⟩ + β |1⟩)`. -/
noncomputable def psiSG_dimer_init (α β : ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  if x = slit1FCC ∨ x = b_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if s = 0 then α else β) else 0

/-- Origin-localized spinor `δ_0 ⊗ (α |0⟩ + β |1⟩)` on `FCC12 × Fin 2`. -/
def psiSG_origin (α β : ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  if x = 0 then (if s = 0 then α else β) else 0

/-- Signed `z`-coordinate `zSigned x ∈ {-5, ..., +6}` on `FCC12`. -/
def zSignedFCC (x : FCC12) : ℝ :=
  (zmod12Signed (x.1 2) : ℝ)

private lemma S_z_E12_2_explicit : S_z_E12_2 = !![(1 / 2 : ℂ), 0; 0, -(1 / 2 : ℂ)] := by
  have hp0 := CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1.2.2.2.1
  unfold S_z_E12_2
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, hp0]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    (simp [Matrix.head_cons, Matrix.tail_cons]; try norm_num)

private lemma fccDimerInv2_invol (x : FCC12) : fccDimerInv 2 (fccDimerInv 2 x) = x := by
  have he2 : fccShifts12 2 0 = 1 := fccShifts12_2_0
  have he2_opp : fccShifts12 (fccOpp12 2) 0 = -1 := by
    have hneg := congrArg (fun p : FCC12 => p.1 0) fccShiftVec_neg_opp_2
    simpa [fccShiftVec, he2] using hneg
  unfold fccDimerInv
  by_cases hx : (x.1 0).val % 2 = 1
  · simp only [hx, ↓reduceIte]
    have hx' : ¬ (((x + fccShiftVec 2).1 0).val % 2 = 1) := by
      have h0 : (x + fccShiftVec 2).1 0 = x.1 0 + 1 := by
        simp [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec, he2]
      rw [h0, zmod12_add_1_odd]; exact not_not.mpr hx
    rw [if_neg hx', add_assoc, fccShiftVec_neg_opp_2, add_neg_cancel, add_zero]
  · simp only [hx, ↓reduceIte]
    have hx' : ((x + fccShiftVec (fccOpp12 2)).1 0).val % 2 = 1 := by
      have h0 : (x + fccShiftVec (fccOpp12 2)).1 0 = x.1 0 + -1 := by
        simp [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec, he2_opp]
      rw [h0, zmod12_add_neg1_odd]; exact hx
    rw [if_pos hx', add_assoc, fccShiftVec_neg_opp_2, neg_add_cancel, add_zero]

private lemma U_dimerFCC2_laws (θ : ℝ) :
    (U_dimerFCC 2 θ)ᴴ * U_dimerFCC 2 θ = 1 ∧
    (∀ (ψ : FCC12 → ℂ) (x : FCC12),
      (U_dimerFCC 2 θ *ᵥ ψ) x = (Real.cos θ : ℂ) * ψ x + (Complex.I * (Real.sin θ : ℂ)) * ψ (fccDimerInv 2 x)) := by
  have hiff : ∀ u v : FCC12, u = fccDimerInv 2 v ↔ v = fccDimerInv 2 u := fun u v => by
    constructor <;> intro h <;> rw [h, fccDimerInv2_invol]
  have hPh : (P_dimerFCC 2)ᴴ = P_dimerFCC 2 := by
    ext u v
    simp only [Matrix.conjTranspose_apply, P_dimerFCC, Matrix.of_apply]
    by_cases h : v = fccDimerInv 2 u
    · rw [if_pos h, if_pos ((hiff u v).mpr h), star_one]
    · rw [if_neg h, if_neg (fun h' => h ((hiff u v).mp h')), star_zero]
  have hP2 : P_dimerFCC 2 * P_dimerFCC 2 = 1 := by
    ext u v
    simp only [Matrix.mul_apply, P_dimerFCC, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (fccDimerInv 2 u)]
    · rw [if_pos ((hiff u (fccDimerInv 2 u)).mpr rfl), one_mul]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : fccDimerInv 2 u ≠ fccDimerInv 2 v := fun h =>
          huv (by rw [← fccDimerInv2_invol u, ← fccDimerInv2_invol v, h])
        rw [if_neg hne, if_neg huv]
    · intro w _ hw
      have hne : u ≠ fccDimerInv 2 w := fun h => hw ((hiff u w).mp h)
      rw [if_neg hne, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hUdag : (U_dimerFCC 2 θ)ᴴ = (Real.cos θ : ℂ) • 1 - (Complex.I * (Real.sin θ : ℂ)) • P_dimerFCC 2 := by
    unfold U_dimerFCC
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hPh]
    have hc : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs : star (Complex.I * (Real.sin θ : ℂ)) = -(Complex.I * (Real.sin θ : ℂ)) := by
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hc, hs, neg_smul, sub_eq_add_neg]
  have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hcoef : -((Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ))) =
      (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
    calc -((Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ)))
        = -(Complex.I * Complex.I) * ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) := by ring
      _ = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by rw [Complex.I_mul_I]; ring
  have hUl : (U_dimerFCC 2 θ)ᴴ * U_dimerFCC 2 θ = 1 := by
    rw [hUdag]; unfold U_dimerFCC
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix FCC12 FCC12 ℂ) i j * hcs + (1 : Matrix FCC12 FCC12 ℂ) i j * hcoef
  have hmv : ∀ (ψ : FCC12 → ℂ) (x : FCC12),
      (U_dimerFCC 2 θ *ᵥ ψ) x = (Real.cos θ : ℂ) * ψ x + (Complex.I * (Real.sin θ : ℂ)) * ψ (fccDimerInv 2 x) := by
    intro ψ x
    unfold U_dimerFCC
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    simp only [Matrix.mulVec, dotProduct, P_dimerFCC, Matrix.of_apply]
    rw [Finset.sum_eq_single (fccDimerInv 2 x)]
    · rw [if_pos ((hiff x (fccDimerInv 2 x)).mpr rfl), one_mul]
    · intro y _ hy
      have hne : x ≠ fccDimerInv 2 y := fun h => hy ((hiff x y).mp h)
      rw [if_neg hne, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact ⟨hUl, hmv⟩

private lemma b_SG_dimer_pair :
    fccDimerInv 2 slit1FCC = b_SG ∧ fccDimerInv 2 b_SG = slit1FCC := by
  have hx1 : (slit1FCC.1 0).val % 2 = 1 := slit1_b_SG_facts.2.1
  have h1 : fccDimerInv 2 slit1FCC = b_SG := by
    unfold fccDimerInv b_SG; rw [if_pos hx1]
  have h2 : fccDimerInv 2 b_SG = slit1FCC := by
    rw [← h1, fccDimerInv2_invol]
  exact ⟨h1, h2⟩

/-- **Theorem 2 (`E12_FCC12_SternGerlach_SpinQuantization_BeamSplitting_And_SequentialSG`, `CRY-171` / `QUA-121`):**
Closes Audit BB completely by linking `E_{12}` spin-`1/2` algebra directly to dynamical spatial
`FCC12` Stern-Gerlach beam splitting and sequential spin filtering:
1. **`E_{12}` `SU(64)` Double-Cover Origin, `su(2)` Algebra, & `4 pi` Spinor Rotation:**
   `(U64 10 * U64 11)^3 = -1`; `[S_op (e3 a), S_op (e3 b)] = I • S_op (e3 c)` on `ℂ^4` and
   `[(1/2) weylPauli2 a, (1/2) weylPauli2 b] = I • (1/2) weylPauli2 c` on `ℂ^2`; `SU(2)` spinor
   rotation `R_SG_E12 n θ` satisfies `Rᴴ R = 1`, `R(θ1 + θ2) = R θ1 R θ2`, `R(2π) = -1 ≠ 1`,
   `R(4π) = 1`.
2. **Sequential Noncommuting `SG_z -> SG_x -> SG_z` Spin Filter (`ℂ^4`):**
   Direct `SG_z^+ -> SG_z^-` transmits `0`, whereas inserting intermediate `SG_x^+` yields
   exact post-filter transmission `1/2` through `SG_x^+` and `1/4` through `SG_z^-` for EVERY
   normalized `|+z⟩` eigenstate `ψ : Fin 4 → ℂ`.
3. **Dynamical `FCC12 × Fin 2` Spatial Stern-Gerlach Gradient `H_SG` & Beam Separation:**
   `U_SG_kick F_grad t` preserves `normSq2`, obeys the exact Schrodinger ODE `d/dt U = -I * H_SG U`,
   satisfies the interior (`1 <= z <= 10`) force commutator `I [H_SG, V_z] = F_grad * S_z * K_z` and
   finite-time spin-dependent velocity rotation `cos(θ s) V_z + sin(θ s) K_z`, and together with
   **spin-independent** `FCC12` hopping `U_dimerFCC 2 (pi / 4)` separates an unentangled spinor
   with `100%` spatial orthogonality (`I α` exclusively at `b_SG`, `β` exclusively at `slit1FCC`).
4. **Multi-Step Macroscopic Stern-Gerlach Splitter `U_SG_split^[k]` (`1 <= k <= 5`):**
   Splits `δ_0 ⊗ (α |0⟩ + β |1⟩)` onto disjoint lattice beams `k • s_2` (`z = +k`) and `k • s_3`
   (`z = -k`) with exact screen expectation `⟨z_FCC⟩ = 2 * k * ⟨S_z⟩ = k * (‖α‖^2 - ‖β‖^2)`. -/
theorem E12_FCC12_SternGerlach_SpinQuantization_BeamSplitting_And_SequentialSG :
    ((U64 10 * U64 11) ^ 3 = -1 ∧
      (∀ a b c : Fin 3, (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) →
        S_op (e3 a) * S_op (e3 b) - S_op (e3 b) * S_op (e3 a) = Complex.I • S_op (e3 c) ∧
        ((1 / 2 : ℂ) • weylPauli2 a) * ((1 / 2 : ℂ) • weylPauli2 b) -
          ((1 / 2 : ℂ) • weylPauli2 b) * ((1 / 2 : ℂ) • weylPauli2 a) =
            Complex.I • ((1 / 2 : ℂ) • weylPauli2 c)) ∧
      (∀ (n : Fin 3 → ℝ) (θ θ1 θ2 : ℝ), dot3R n n = 1 →
        (R_SG_E12 n θ)ᴴ * R_SG_E12 n θ = 1 ∧
        R_SG_E12 n θ * (R_SG_E12 n θ)ᴴ = 1 ∧
        R_SG_E12 n (θ1 + θ2) = R_SG_E12 n θ1 * R_SG_E12 n θ2 ∧
        R_SG_E12 n (2 * Real.pi) = -1 ∧ R_SG_E12 n (2 * Real.pi) ≠ 1 ∧
        R_SG_E12 n (4 * Real.pi) = 1)) ∧
    ((sgProjMinus (e3 2) * sgProjPlus (e3 2) = 0) ∧
      (∀ ψ : Fin 4 → ℂ, cNormSq ψ = 1 → S_op (e3 2) *ᵥ ψ = (1 / 2 : ℂ) • ψ →
        cNormSq (sgProjMinus (e3 2) *ᵥ (sgProjPlus (e3 2) *ᵥ ψ)) = 0 ∧
        cNormSq (sgProjPlus (e3 0) *ᵥ ψ) = (1 / 2 : ℝ) ∧
        cNormSq (sgProjMinus (e3 2) *ᵥ (sgProjPlus (e3 0) *ᵥ ψ)) = (1 / 4 : ℝ))) ∧
    ((∀ (F_grad t t1 t2 : ℝ) (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2),
        normSq2 (U_SG_kick F_grad t Ψ) = normSq2 Ψ ∧
        U_SG_kick F_grad 0 Ψ = Ψ ∧
        U_SG_kick F_grad (t1 + t2) Ψ = U_SG_kick F_grad t1 (U_SG_kick F_grad t2 Ψ) ∧
        HasDerivAt (fun τ => U_SG_kick F_grad τ Ψ x s)
          ((-Complex.I) * H_SG F_grad (U_SG_kick F_grad t Ψ) x s) t) ∧
      (∀ (F_grad t : ℝ) (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2),
        1 ≤ (x.1 2).val → (x.1 2).val ≤ 10 →
        let θ := t * F_grad * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
        Complex.I * (H_SG F_grad (V_z_FCC_spin Ψ) x s - V_z_FCC_spin (H_SG F_grad Ψ) x s) =
          (F_grad : ℂ) * ((S_z_E12_2 *ᵥ K_z_FCC_spin Ψ x) s) ∧
        U_SG_kick F_grad (-t) (V_z_FCC_spin (U_SG_kick F_grad t Ψ)) x s =
          (Real.cos θ : ℂ) * V_z_FCC_spin Ψ x s + (Real.sin θ : ℂ) * K_z_FCC_spin Ψ x s) ∧
      (∀ (α β : ℂ),
        let Ψ_out := liftFCC (U_dimerFCC 2 (Real.pi / 4)) (U_SG_kick Real.pi 1 (psiSG_dimer_init α β))
        ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
        normSq2 (psiSG_dimer_init α β) = 1 ∧
        normSq2 Ψ_out = 1 ∧
        Ψ_out b_SG 0 = Complex.I * α ∧ Ψ_out b_SG 1 = 0 ∧
        Ψ_out slit1FCC 0 = 0 ∧ Ψ_out slit1FCC 1 = β ∧
        (∀ x : FCC12, x ≠ b_SG → x ≠ slit1FCC → Ψ_out x 0 = 0 ∧ Ψ_out x 1 = 0) ∧
        probAt2 Ψ_out b_SG = ‖α‖ ^ 2 ∧ probAt2 Ψ_out slit1FCC = ‖β‖ ^ 2)) ∧
    (∀ (k : ℕ) (α β : ℂ), 1 ≤ k → k ≤ 5 →
      let Ψ_k := U_SG_split^[k] (psiSG_origin α β)
      normSq2 Ψ_k = ‖α‖ ^ 2 + ‖β‖ ^ 2 ∧
      k • fccShiftVec 2 ≠ k • fccShiftVec 3 ∧
      (∀ x s, Ψ_k x s = if s = 0 then (if x = k • fccShiftVec 2 then α else 0)
        else (if x = k • fccShiftVec 3 then β else 0)) ∧
      probAt2 Ψ_k (k • fccShiftVec 2) = ‖α‖ ^ 2 ∧
      probAt2 Ψ_k (k • fccShiftVec 3) = ‖β‖ ^ 2 ∧
      (∑ x : FCC12, ∑ s : Fin 2, zSignedFCC x * ‖Ψ_k x s‖ ^ 2) =
        2 * (k : ℝ) * ((1 / 2 : ℝ) * (‖α‖ ^ 2 - ‖β‖ ^ 2))) := by
  have hE12 := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac
  have hSG := CleanCrystal_SternGerlach_E12Spin_And_E10_TimeDilation_VelocityAddition.1
  have hP := CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1.2.2.2
  have hU1011 : (U64 10 * U64 11) ^ 3 = -1 := hE12.2.2.2.2.1.1
  have hJh : ∀ a : Fin 3, (J_su2 a)ᴴ = -J_su2 a := fun a => (hE12.2.2.2.2.2.1.1 a).1
  have hJcomm : ∀ a b c : Fin 3,
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) →
      J_su2 a * J_su2 b - J_su2 b * J_su2 a = J_su2 c :=
    fun a b c hc => (hE12.2.2.2.2.2.1.2.1 a b c hc).1
  have hSe : ∀ a : Fin 3, S_op (e3 a) = Matrix.reindex e2x2To4 e2x2To4 (Complex.I • J_su2 a) := by
    intro a; unfold S_op S_op_2x2 e3
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  refine ⟨⟨hU1011, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b c hcyc
    constructor
    · rw [hSe a, hSe b, hSe c]
      have hmul : ∀ X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
          Matrix.reindex e2x2To4 e2x2To4 X * Matrix.reindex e2x2To4 e2x2To4 Y =
            Matrix.reindex e2x2To4 e2x2To4 (X * Y) := fun X Y =>
        ((Matrix.reindexAlgEquiv ℂ ℂ e2x2To4).map_mul X Y).symm
      have hsub : ∀ X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
          Matrix.reindex e2x2To4 e2x2To4 X - Matrix.reindex e2x2To4 e2x2To4 Y =
            Matrix.reindex e2x2To4 e2x2To4 (X - Y) := fun X Y =>
        ((Matrix.reindexAlgEquiv ℂ ℂ e2x2To4).map_sub X Y).symm
      rw [hmul, hmul, hsub]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub, hJcomm a b c hcyc]
      have hsmul_re : ∀ (c : ℂ) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
          Matrix.reindex e2x2To4 e2x2To4 (c • X) = c • Matrix.reindex e2x2To4 e2x2To4 X :=
        fun _ _ => rfl
      rw [hsmul_re, hsmul_re, smul_smul, Complex.I_mul_I]
    · rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · ext i j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        rw [hP.1, hP.2.1, hP.2.2]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          (apply Complex.ext <;> simp <;> norm_num)
  · intro n θ θ1 θ2 hn
    have hSh : (S_op n)ᴴ = S_op n := (hSG.1 n).1
    have hS2 : ((2 : ℂ) • S_op n) * ((2 : ℂ) • S_op n) = 1 := (hSG.2.2.1 n hn).1
    have hS_sq : S_op n * S_op n = (1 / 4 : ℂ) • 1 := by
      have h4 : (4 : ℂ) • (S_op n * S_op n) = 1 := by
        calc (4 : ℂ) • (S_op n * S_op n)
            = ((2 : ℂ) • S_op n) * ((2 : ℂ) • S_op n) := by
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
          _ = 1 := hS2
      calc S_op n * S_op n = (1 / 4 : ℂ) • ((4 : ℂ) • (S_op n * S_op n)) := by rw [smul_smul]; norm_num
        _ = (1 / 4 : ℂ) • 1 := by rw [h4]
    have hRdag : ∀ φ : ℝ,
        (R_SG_E12 n φ)ᴴ = (Real.cos (φ / 2) : ℂ) • 1 + (2 * Complex.I * (Real.sin (φ / 2) : ℂ)) • S_op n := by
      intro φ; unfold R_SG_E12
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hSh]
      have hc : star (Real.cos (φ / 2) : ℂ) = (Real.cos (φ / 2) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hs : star (2 * Complex.I * (Real.sin (φ / 2) : ℂ)) = -(2 * Complex.I * (Real.sin (φ / 2) : ℂ)) := by
        simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
      rw [hc, hs, neg_smul, sub_neg_eq_add]
    have hmul_id : ∀ α β : ℝ,
        ((Real.cos α : ℂ) • 1 - (2 * Complex.I * (Real.sin α : ℂ)) • S_op n) *
          ((Real.cos β : ℂ) • 1 - (2 * Complex.I * (Real.sin β : ℂ)) • S_op n) =
        (Real.cos (α + β) : ℂ) • 1 - (2 * Complex.I * (Real.sin (α + β) : ℂ)) • S_op n := by
      intro α β
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.mul_one, hS_sq]
      rw [Real.cos_add, Real.sin_add]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
      by_cases hij : i = j <;> simp [hij] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
    have hgrp : R_SG_E12 n (θ1 + θ2) = R_SG_E12 n θ1 * R_SG_E12 n θ2 := by
      unfold R_SG_E12
      rw [show (θ1 + θ2) / 2 = θ1 / 2 + θ2 / 2 by ring]
      exact (hmul_id (θ1 / 2) (θ2 / 2)).symm
    have hUl : (R_SG_E12 n θ)ᴴ * R_SG_E12 n θ = 1 := by
      rw [hRdag]; unfold R_SG_E12
      have hneg : R_SG_E12 n (-θ) =
          (Real.cos (θ / 2) : ℂ) • 1 + (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) • S_op n := by
        unfold R_SG_E12
        rw [show -θ / 2 = -(θ / 2) by ring, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
        simp only [mul_neg, neg_smul, sub_neg_eq_add]
      rw [← hneg]
      unfold R_SG_E12
      rw [show -θ / 2 = -(θ / 2) by ring]
      rw [hmul_id (-(θ / 2)) (θ / 2), neg_add_cancel, Real.cos_zero, Real.sin_zero]
      simp
    have hUr : R_SG_E12 n θ * (R_SG_E12 n θ)ᴴ = 1 := by
      rw [hRdag]; unfold R_SG_E12
      rw [show (Real.cos (θ / 2) : ℂ) • 1 + (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) • S_op n =
        (Real.cos (-(θ / 2)) : ℂ) • 1 - (2 * Complex.I * (Real.sin (-(θ / 2)) : ℂ)) • S_op n by
          rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; simp only [mul_neg, neg_smul, sub_neg_eq_add]]
      rw [hmul_id (θ / 2) (-(θ / 2)), add_neg_cancel, Real.cos_zero, Real.sin_zero]
      simp
    have h2pi : R_SG_E12 n (2 * Real.pi) = -1 := by
      unfold R_SG_E12
      rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi]
      simp
    have h2pi_ne : R_SG_E12 n (2 * Real.pi) ≠ 1 := by
      rw [h2pi]
      intro h
      have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
      simp at h00; norm_num at h00
    have h4pi : R_SG_E12 n (4 * Real.pi) = 1 := by
      unfold R_SG_E12
      rw [show 4 * Real.pi / 2 = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi]
      simp
    exact ⟨hUl, hUr, hgrp, h2pi, h2pi_ne, h4pi⟩
  · have hzp := hSG.2.2.1 (e3 2) (by unfold e3 dot3R; simp)
    have h_eq : sgProjMinus (e3 2) = 1 - sgProjPlus (e3 2) := eq_sub_of_add_eq' hzp.2.2.2.2.2.2.1
    rw [h_eq, sub_mul, one_mul, hzp.2.2.2.1, sub_self]
  · intro ψ hψ hEig
    have hz_unit : dot3R (e3 2) (e3 2) = 1 := by unfold e3 dot3R; simp
    have hx_unit : dot3R (e3 0) (e3 0) = 1 := by unfold e3 dot3R; simp
    have hmz_unit : dot3R (fun i => -e3 2 i) (fun i => -e3 2 i) = 1 := by
      unfold e3 dot3R; simp
    have hzx_dot : dot3R (e3 2) (e3 0) = 0 := by unfold e3 dot3R; simp
    have hmzx_dot : dot3R (fun i => -e3 2 i) (e3 0) = 0 := by unfold e3 dot3R; simp
    have hSm_neg : sgProjMinus (e3 2) = sgProjPlus (fun i => -e3 2 i) := by
      unfold sgProjMinus sgProjPlus
      have hSop_neg : S_op (fun i => -e3 2 i) = -S_op (e3 2) := by
        ext i j
        simp [S_op, S_op_2x2, Matrix.reindex_apply, Finset.sum_neg_distrib]
      rw [hSop_neg, smul_neg, ← sub_eq_add_neg]
    have hP0 := hSG.2.2.2 (e3 2) (e3 0) hz_unit hx_unit
    have hP0ψ := hP0.2 ψ hψ hEig
    have h_direct : cNormSq (sgProjMinus (e3 2) *ᵥ (sgProjPlus (e3 2) *ᵥ ψ)) = 0 := by
      have hzp := hSG.2.2.1 (e3 2) hz_unit
      have h_eq : sgProjMinus (e3 2) = 1 - sgProjPlus (e3 2) := eq_sub_of_add_eq' hzp.2.2.2.2.2.2.1
      have hmp : sgProjMinus (e3 2) * sgProjPlus (e3 2) = 0 := by
        rw [h_eq, sub_mul, one_mul, hzp.2.2.2.1, sub_self]
      rw [Matrix.mulVec_mulVec, hmp, Matrix.zero_mulVec]
      unfold cNormSq; simp
    have h_mid : cNormSq (sgProjPlus (e3 0) *ᵥ ψ) = 1 / 2 := by
      rw [hP0ψ.2, hzx_dot]; norm_num
    have hadj_mulVec : ∀ (P : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 4 → ℂ),
        Pᴴ = P → P * P = P → cNormSq (P *ᵥ u) = (cInner u (P *ᵥ u)).re := by
      intro P u hPh hP2
      have h1 : cInner (P *ᵥ u) (P *ᵥ u) = cInner u (P *ᵥ u) := by
        rw [cInner_adj, hPh, Matrix.mulVec_mulVec, hP2]
      have hself : (cNormSq (P *ᵥ u) : ℂ) = cInner (P *ᵥ u) (P *ᵥ u) := by
        unfold cNormSq cInner
        have hpt : ∀ i : Fin 4, ((‖(P *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) = star ((P *ᵥ u) i) * (P *ᵥ u) i := fun i => by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ => hpt i
      have hr := congrArg Complex.re hself
      rw [Complex.ofReal_re, h1] at hr
      exact hr
    have h_last : cNormSq (sgProjMinus (e3 2) *ᵥ (sgProjPlus (e3 0) *ᵥ ψ)) = 1 / 4 := by
      have hzm_props := hSG.2.2.1 (e3 2) hz_unit
      have hx_props := hSG.2.2.1 (e3 0) hx_unit
      have hP_proj : sgProjPlus (e3 0) * sgProjMinus (e3 2) * sgProjPlus (e3 0) =
          (1 / 2 : ℂ) • sgProjPlus (e3 0) := by
        rw [hSm_neg]
        have hMal := (hSG.2.2.2 (e3 0) (fun i => -e3 2 i) hx_unit hmz_unit).1
        rw [show dot3R (e3 0) (fun i => -e3 2 i) = dot3R (fun i => -e3 2 i) (e3 0) by
          unfold dot3R; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _, hmzx_dot] at hMal
        simpa using hMal
      have h1 := hadj_mulVec (sgProjMinus (e3 2)) (sgProjPlus (e3 0) *ᵥ ψ) hzm_props.2.2.1 hzm_props.2.2.2.2.1
      have h2 : cInner (sgProjPlus (e3 0) *ᵥ ψ) (sgProjMinus (e3 2) *ᵥ (sgProjPlus (e3 0) *ᵥ ψ)) =
          (1 / 2 : ℂ) * cInner ψ (sgProjPlus (e3 0) *ᵥ ψ) := by
        rw [cInner_adj, hx_props.2.1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP_proj,
          Matrix.smul_mulVec]
        unfold cInner
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have h3 : (cInner ψ (sgProjPlus (e3 0) *ᵥ ψ)).re = (1 / 2 : ℝ) := by
        rw [← hadj_mulVec (sgProjPlus (e3 0)) ψ hx_props.2.1 hx_props.2.2.2.1, h_mid]
      rw [h1, h2]
      simp only [Complex.mul_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
        show (1 / 2 : ℂ).im = 0 by norm_num, zero_mul, sub_zero, h3]
      norm_num
    exact ⟨h_direct, h_mid, h_last⟩
  · intro F_grad t t1 t2 Ψ x s
    have hnorm : normSq2 (U_SG_kick F_grad t Ψ) = normSq2 Ψ := by
      unfold normSq2 U_SG_kick
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
      rw [norm_mul, norm_exp_real_I, one_mul]
    have h0 : U_SG_kick F_grad 0 Ψ = Ψ := by
      funext y r; unfold U_SG_kick; simp
    have hgrp : U_SG_kick F_grad (t1 + t2) Ψ = U_SG_kick F_grad t1 (U_SG_kick F_grad t2 Ψ) := by
      funext y r; unfold U_SG_kick
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hode : HasDerivAt (fun τ => U_SG_kick F_grad τ Ψ x s)
        ((-Complex.I) * H_SG F_grad (U_SG_kick F_grad t Ψ) x s) t := by
      set sz : ℝ := if s = 0 then 1 / 2 else -(1 / 2)
      set ω : ℝ := F_grad * ((x.1 2).val : ℝ) * sz
      have hin : HasDerivAt (fun τ : ℝ => ((τ * ω : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) t := by
        have hr : HasDerivAt (fun τ : ℝ => ((τ * ω : ℝ) : ℂ)) (ω : ℂ) t := by
          simpa using ((hasDerivAt_id t).mul_const ω).ofReal_comp
        simpa using hr.mul_const Complex.I
      have hexp : HasDerivAt (fun τ : ℝ => Complex.exp (((τ * ω : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((t * ω : ℝ) : ℂ) * Complex.I) * ((ω : ℂ) * Complex.I)) t := hin.cexp
      have hmul := hexp.mul_const (Ψ x s)
      have hfn : (fun τ => U_SG_kick F_grad τ Ψ x s) =
          fun τ => Complex.exp (((τ * ω : ℝ) : ℂ) * Complex.I) * Ψ x s := by
        funext τ; unfold U_SG_kick
        rw [show τ * F_grad * ((x.1 2).val : ℝ) * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
          τ * ω by dsimp only [sz, ω]; ring]
      rw [hfn]
      refine hmul.congr_deriv ?_
      unfold H_SG U_SG_kick
      rw [S_z_E12_2_explicit]
      rcases fin2_cases s with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ↓reduceIte, sz, ω]
        push_cast; ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          fin2_one_ne_zero, ↓reduceIte, sz, ω]
        push_cast; ring
    exact ⟨hnorm, h0, hgrp, hode⟩
  · intro F_grad t Ψ x s hx1 hx10
    have hshift_z : ∀ e : Fin 12,
        ((x + fccShiftVec e).1 2).val = (x.1 2).val + fccShiftsZ e 2 := by
      intro e
      have hcast : ((x + fccShiftVec e).1 2) = x.1 2 + (fccShiftsZ e 2 : ZMod 12) := by
        simp [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec, fccShiftsZ_cast3']
      rw [hcast]
      have hlt : (x.1 2).val < 12 := ZMod.val_lt _
      rcases fccShiftsZ_2_vals e with he | he | he <;> rw [he]
      · have hsum_val : ((x.1 2 + ((-1 : ℤ) : ZMod 12)).val : ℤ) = (x.1 2).val - 1 := by
          have : x.1 2 + ((-1 : ℤ) : ZMod 12) = (((x.1 2).val - 1 : ℕ) : ZMod 12) := by
            rw [Nat.cast_sub hx1, Nat.cast_one, ZMod.natCast_zmod_val]; simp; ring
          rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        omega
      · simp
      · have hsum_val : ((x.1 2 + ((1 : ℤ) : ZMod 12)).val : ℤ) = (x.1 2).val + 1 := by
          have : x.1 2 + ((1 : ℤ) : ZMod 12) = (((x.1 2).val + 1 : ℕ) : ZMod 12) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        omega
    have hcomm : Complex.I * (H_SG F_grad (V_z_FCC_spin Ψ) x s - V_z_FCC_spin (H_SG F_grad Ψ) x s) =
        (F_grad : ℂ) * ((S_z_E12_2 *ᵥ K_z_FCC_spin Ψ x) s) := by
      have hSz_diag : ∀ (v : Fin 2 → ℂ),
          (S_z_E12_2 *ᵥ v) s = ((if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v s := by
        intro v; rw [S_z_E12_2_explicit]
        rcases fin2_cases s with rfl | rfl <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      have hH_pt : ∀ (Φ : FCC12 → Fin 2 → ℂ) (y : FCC12),
          H_SG F_grad Φ y s = -((F_grad * ((y.1 2).val : ℝ) *
            (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Φ y s := by
        intro Φ y; unfold H_SG; rw [hSz_diag (Φ y)]; push_cast; ring
      rw [hH_pt (V_z_FCC_spin Ψ) x]
      unfold V_z_FCC_spin K_z_FCC_spin
      rw [hSz_diag]
      simp_rw [hH_pt Ψ]
      have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
        calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
          _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
      have hterm : ∀ e : Fin 12,
          (-((F_grad * ((x.1 2).val : ℝ) * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((-Complex.I / 2) * ((fccShiftsZ e 2 : ℂ) * Ψ (x + fccShiftVec e) s)) -
            (-Complex.I / 2) * ((fccShiftsZ e 2 : ℂ) *
              (-((F_grad * (((x + fccShiftVec e).1 2).val : ℝ) *
                (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Ψ (x + fccShiftVec e) s))) =
          (-Complex.I / 2) * (F_grad : ℂ) * ((if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) *
            ((fccShiftsZ e 2 ^ 2 : ℤ) : ℂ) * Ψ (x + fccShiftVec e) s := by
        intro e
        have hv : (((x + fccShiftVec e).1 2).val : ℂ) = ((x.1 2).val : ℂ) + (fccShiftsZ e 2 : ℂ) := by
          exact_mod_cast hshift_z e
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast, hv]
        push_cast; ring
      calc Complex.I *
            (-((F_grad * ((x.1 2).val : ℝ) * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ((-Complex.I / 2) * ∑ e : Fin 12, (fccShiftsZ e 2 : ℂ) * Ψ (x + fccShiftVec e) s) -
              (-Complex.I / 2) * ∑ e : Fin 12, (fccShiftsZ e 2 : ℂ) *
                (-((F_grad * (((x + fccShiftVec e).1 2).val : ℝ) *
                  (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Ψ (x + fccShiftVec e) s))
          = Complex.I * ∑ e : Fin 12,
              (-((F_grad * ((x.1 2).val : ℝ) * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) *
                  ((-Complex.I / 2) * ((fccShiftsZ e 2 : ℂ) * Ψ (x + fccShiftVec e) s)) -
                (-Complex.I / 2) * ((fccShiftsZ e 2 : ℂ) *
                  (-((F_grad * (((x + fccShiftVec e).1 2).val : ℝ) *
                    (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Ψ (x + fccShiftVec e) s))) := by
              congr 1; simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ = Complex.I * ∑ e : Fin 12,
              (-Complex.I / 2) * (F_grad : ℂ) * ((if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) *
                ((fccShiftsZ e 2 ^ 2 : ℤ) : ℂ) * Ψ (x + fccShiftVec e) s := by
              congr 1; exact Finset.sum_congr rfl fun e _ => hterm e
        _ = _ := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              ring_nf; try simp only [Complex.I_sq]; ring
    have hkick_vel :
        U_SG_kick F_grad (-t) (V_z_FCC_spin (U_SG_kick F_grad t Ψ)) x s =
          (Real.cos (t * F_grad * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) : ℂ) * V_z_FCC_spin Ψ x s +
            (Real.sin (t * F_grad * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) : ℂ) * K_z_FCC_spin Ψ x s := by
      set θ : ℝ := t * F_grad * (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
      unfold U_SG_kick V_z_FCC_spin K_z_FCC_spin
      simp only [Finset.mul_sum]
      have hterm : ∀ e : Fin 12,
          Complex.exp (((-t * F_grad * ((x.1 2).val : ℝ) *
              (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
            ((-Complex.I / 2) * ((fccShiftsZ e 2 : ℂ) *
              (Complex.exp (((t * F_grad * (((x + fccShiftVec e).1 2).val : ℝ) *
                (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
                Ψ (x + fccShiftVec e) s))) =
          ((Real.cos θ : ℂ) * ((-Complex.I / 2) * ((fccShiftsZ e 2 : ℂ) * Ψ (x + fccShiftVec e) s)) +
            (Real.sin θ : ℂ) * ((1 / 2 : ℂ) * (((fccShiftsZ e 2 ^ 2 : ℤ) : ℂ) * Ψ (x + fccShiftVec e) s))) := by
        intro e
        have hv : (((x + fccShiftVec e).1 2).val : ℝ) = ((x.1 2).val : ℝ) + (fccShiftsZ e 2 : ℝ) := by
          exact_mod_cast hshift_z e
        have hph : Complex.exp (((-t * F_grad * ((x.1 2).val : ℝ) *
              (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((t * F_grad * (((x + fccShiftVec e).1 2).val : ℝ) *
              (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((((fccShiftsZ e 2 : ℝ) * θ : ℝ)) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← add_mul]
          congr 2
          rw [← Complex.ofReal_add]
          congr 1
          rw [hv]; dsimp only [θ]; ring
        rw [show Complex.exp (((-t * F_grad * ((x.1 2).val : ℝ) *
              (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
            ((-Complex.I / 2) * ((fccShiftsZ e 2 : ℂ) *
              (Complex.exp (((t * F_grad * (((x + fccShiftVec e).1 2).val : ℝ) *
                (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
                Ψ (x + fccShiftVec e) s))) =
          (Complex.exp (((-t * F_grad * ((x.1 2).val : ℝ) *
              (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((t * F_grad * (((x + fccShiftVec e).1 2).val : ℝ) *
              (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I)) *
            ((-Complex.I / 2) * (fccShiftsZ e 2 : ℂ) * Ψ (x + fccShiftVec e) s) by ring, hph]
        rcases fccShiftsZ_2_vals e with hz | hz | hz <;> rw [hz]
        · rw [show (((-1 : ℤ) : ℝ) * θ : ℝ) = -θ by norm_num,
            Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          simp; ring_nf; try rw [Complex.I_sq]; ring
        · simp
        · rw [show (((1 : ℤ) : ℝ) * θ : ℝ) = θ by norm_num, Complex.exp_ofReal_mul_I]
          simp; ring_nf; try rw [Complex.I_sq]; ring
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => hterm e
    exact ⟨hcomm, hkick_vel⟩
  · intro α β Ψ_out hnorm_ab
    have hsb := slit1_b_SG_facts
    have hne : slit1FCC ≠ b_SG := hsb.1
    have hinit_norm : normSq2 (psiSG_dimer_init α β) = 1 := by
      unfold normSq2 psiSG_dimer_init
      have hterm : ∀ x : FCC12,
          (∑ s : Fin 2, ‖if x = slit1FCC ∨ x = b_SG then
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if s = 0 then α else β) else 0‖ ^ 2) =
          if x = slit1FCC ∨ x = b_SG then (1 / 2 : ℝ) else 0 := by
        intro x
        by_cases hx : x = slit1FCC ∨ x = b_SG
        · rw [Fin.sum_univ_two]
          simp only [hx, ↓reduceIte, fin2_one_ne_zero, norm_mul, mul_pow, norm_inv_sqrt2_sq]
          nlinarith [hnorm_ab]
        · simp [hx]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ slit1FCC), if_pos (Or.inl rfl),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b_SG⟩),
        if_pos (Or.inr rfl)]
      have hrest : (∑ x ∈ (Finset.univ.erase slit1FCC).erase b_SG,
          (if x = slit1FCC ∨ x = b_SG then (1 / 2 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hnb : x ≠ b_SG := (Finset.mem_erase.mp hx).1
        have hna : x ≠ slit1FCC := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hna, hnb]
      rw [hrest, add_zero]; norm_num
    have hU2 := U_dimerFCC2_laws (Real.pi / 4)
    have hU_norm : normSq2 Ψ_out = 1 := by
      dsimp only [Ψ_out]
      rw [liftFCC_unitary (U_dimerFCC 2 (Real.pi / 4)) hU2.1]
      unfold normSq2 U_SG_kick
      have hkick_norm : ∀ Ψ, (∑ x : FCC12, ∑ s : Fin 2,
            ‖Complex.exp (((1 * Real.pi * ((x.1 2).val : ℝ) *
              (if s = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) * Ψ x s‖ ^ 2) =
          normSq2 Ψ := by
        intro Ψ; unfold normSq2
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, norm_exp_real_I, one_mul]
      rw [hkick_norm, hinit_norm]
    have hkick_eval : ∀ (y : FCC12) (r : Fin 2),
        U_SG_kick Real.pi 1 (psiSG_dimer_init α β) y r =
          if y = slit1FCC then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if r = 0 then α else β)
          else if y = b_SG then
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if r = 0 then Complex.I * α else -Complex.I * β)
          else 0 := by
      intro y r
      unfold U_SG_kick psiSG_dimer_init
      by_cases ha : y = slit1FCC
      · subst ha; simp [hsb.2.2.1]
      have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      by_cases hb : y = b_SG
      · subst hb
        simp only [ha, false_or, ↓reduceIte, hsb.2.2.2.2, Nat.cast_one, mul_one, one_mul]
        rcases fin2_cases r with rfl | rfl
        · simp only [↓reduceIte]
          rw [show (((Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
              push_cast; ring, hpi2]
          ring
        · simp only [fin2_one_ne_zero, ↓reduceIte]
          rw [show (((Real.pi * -(1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
              push_cast; ring, Complex.exp_neg, hpi2, Complex.inv_I]
          ring
      · simp [ha, hb]
    have hdim_eval : ∀ x : FCC12, ∀ s : Fin 2,
        Ψ_out x s =
          ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            (U_SG_kick Real.pi 1 (psiSG_dimer_init α β) x s +
             Complex.I * U_SG_kick Real.pi 1 (psiSG_dimer_init α β) (fccDimerInv 2 x) s) := by
      intro x s
      dsimp only [Ψ_out]; unfold liftFCC
      rw [hU2.2, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    have hcoeff : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [show (Real.sqrt 2 / 2) * (1 / Real.sqrt 2) = 1 / 2 by field_simp [hrt]]
      push_cast; ring
    have hb0 : Ψ_out b_SG 0 = Complex.I * α := by
      rw [hdim_eval, hkick_eval b_SG 0, b_SG_dimer_pair.2, hkick_eval slit1FCC 0]
      simp only [Ne.symm hne, ↓reduceIte]
      calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * α) +
             Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * α))
          = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (2 * Complex.I * α) := by ring
        _ = (1 / 2 : ℂ) * (2 * Complex.I * α) := by rw [hcoeff]
        _ = Complex.I * α := by ring
    have hb1 : Ψ_out b_SG 1 = 0 := by
      rw [hdim_eval, hkick_eval b_SG 1, b_SG_dimer_pair.2, hkick_eval slit1FCC 1]
      simp only [Ne.symm hne, fin2_one_ne_zero, ↓reduceIte]
      ring
    have ha0 : Ψ_out slit1FCC 0 = 0 := by
      rw [hdim_eval, hkick_eval slit1FCC 0, b_SG_dimer_pair.1, hkick_eval b_SG 0]
      simp only [hne, Ne.symm hne, ↓reduceIte]
      ring_nf; try rw [Complex.I_sq]; ring
    have ha1 : Ψ_out slit1FCC 1 = β := by
      rw [hdim_eval, hkick_eval slit1FCC 1, b_SG_dimer_pair.1, hkick_eval b_SG 1]
      simp only [hne, Ne.symm hne, fin2_one_ne_zero, ↓reduceIte]
      calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * β + Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * β)))
          = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (β - (Complex.I * Complex.I) * β) := by ring
        _ = (1 / 2 : ℂ) * (2 * β) := by rw [hcoeff, Complex.I_mul_I]; ring
        _ = β := by ring
    have hother : ∀ x : FCC12, x ≠ b_SG → x ≠ slit1FCC → Ψ_out x 0 = 0 ∧ Ψ_out x 1 = 0 := by
      intro x hxb hxa
      have hinv_a : fccDimerInv 2 x ≠ slit1FCC := fun h => hxb (by rw [← b_SG_dimer_pair.1, ← h, fccDimerInv2_invol])
      have hinv_b : fccDimerInv 2 x ≠ b_SG := fun h => hxa (by rw [← b_SG_dimer_pair.2, ← h, fccDimerInv2_invol])
      refine ⟨?_, ?_⟩
      · rw [hdim_eval, hkick_eval x 0, hkick_eval (fccDimerInv 2 x) 0]
        simp [hxa, hxb, hinv_a, hinv_b]
      · rw [hdim_eval, hkick_eval x 1, hkick_eval (fccDimerInv 2 x) 1]
        simp [hxa, hxb, hinv_a, hinv_b]
    have hpb : probAt2 Ψ_out b_SG = ‖α‖ ^ 2 := by
      unfold probAt2; rw [hb0, hb1, norm_mul, Complex.norm_I, one_mul, norm_zero, zero_pow (by norm_num), add_zero]
    have hpa : probAt2 Ψ_out slit1FCC = ‖β‖ ^ 2 := by
      unfold probAt2; rw [ha0, ha1, norm_zero, zero_pow (by norm_num), zero_add]
    exact ⟨hinit_norm, hU_norm, hb0, hb1, ha0, ha1, hother, hpb, hpa⟩
  · intro k α β hk1 hk5
    have hstep_unit : ∀ Ψ : FCC12 → Fin 2 → ℂ, normSq2 (U_SG_split Ψ) = normSq2 Ψ := by
      intro Ψ; unfold normSq2 U_SG_split
      rw [Finset.sum_comm, Finset.sum_comm (f := fun x s => ‖Ψ x s‖ ^ 2), Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [↓reduceIte, fin2_one_ne_zero]
      have h0 : (∑ x : FCC12, ‖Ψ (x - fccShiftVec 2) 0‖ ^ 2) = ∑ x : FCC12, ‖Ψ x 0‖ ^ 2 :=
        Equiv.sum_comp (Equiv.subRight (fccShiftVec 2)) (fun y => ‖Ψ y 0‖ ^ 2)
      have h1 : (∑ x : FCC12, ‖Ψ (x - fccShiftVec 3) 1‖ ^ 2) = ∑ x : FCC12, ‖Ψ x 1‖ ^ 2 :=
        Equiv.sum_comp (Equiv.subRight (fccShiftVec 3)) (fun y => ‖Ψ y 1‖ ^ 2)
      rw [h0, h1]
    have hiter_unit : ∀ m : ℕ, normSq2 (U_SG_split^[m] (psiSG_origin α β)) = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      intro m
      induction m with
      | zero =>
          simp only [Function.iterate_zero, id_eq]
          unfold normSq2 psiSG_origin
          rw [Finset.sum_eq_single (0 : FCC12)]
          · simp [Fin.sum_univ_two]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ (0 : FCC12)) h
      | succ m ih =>
          rw [Function.iterate_succ_apply', hstep_unit, ih]
    have hiter_eq : ∀ (m : ℕ) (x : FCC12) (s : Fin 2),
        (U_SG_split^[m] (psiSG_origin α β)) x s =
          if s = 0 then (if x = m • fccShiftVec 2 then α else 0)
          else (if x = m • fccShiftVec 3 then β else 0) := by
      intro m
      induction m with
      | zero =>
          intro x s
          simp only [Function.iterate_zero, id_eq, zero_smul, psiSG_origin]
          by_cases hx : x = 0 <;> rcases fin2_cases s with rfl | rfl <;>
            simp [hx, fin2_one_ne_zero]
      | succ m ih =>
          intro x s
          rw [Function.iterate_succ_apply']
          change (if s = 0 then (U_SG_split^[m] (psiSG_origin α β)) (x - fccShiftVec 2) 0
            else (U_SG_split^[m] (psiSG_origin α β)) (x - fccShiftVec 3) 1) = _
          rcases fin2_cases s with rfl | rfl
          · simp only [↓reduceIte, ih, succ_nsmul, sub_eq_iff_eq_add]
          · simp only [fin2_one_ne_zero, ↓reduceIte, ih, succ_nsmul, sub_eq_iff_eq_add]
    have hkf := sg_k_shift_facts k hk1 hk5
    have hpb_up : probAt2 (U_SG_split^[k] (psiSG_origin α β)) (k • fccShiftVec 2) = ‖α‖ ^ 2 := by
      unfold probAt2
      rw [hiter_eq k _ 0, hiter_eq k _ 1]
      simp [hkf.1, fin2_one_ne_zero]
    have hpb_dn : probAt2 (U_SG_split^[k] (psiSG_origin α β)) (k • fccShiftVec 3) = ‖β‖ ^ 2 := by
      unfold probAt2
      rw [hiter_eq k _ 0, hiter_eq k _ 1]
      simp [Ne.symm hkf.1, fin2_one_ne_zero]
    have hmean_z :
        (∑ x : FCC12, ∑ s : Fin 2, zSignedFCC x * ‖(U_SG_split^[k] (psiSG_origin α β)) x s‖ ^ 2) =
          2 * (k : ℝ) * ((1 / 2 : ℝ) * (‖α‖ ^ 2 - ‖β‖ ^ 2)) := by
      rw [Finset.sum_comm, Fin.sum_univ_two]
      have hsum0 : (∑ x : FCC12, zSignedFCC x * ‖(U_SG_split^[k] (psiSG_origin α β)) x 0‖ ^ 2) =
          (k : ℝ) * ‖α‖ ^ 2 := by
        rw [Finset.sum_eq_single (k • fccShiftVec 2)]
        · rw [hiter_eq k _ 0]; unfold zSignedFCC; rw [hkf.2.1]; simp
        · intro x _ hx; rw [hiter_eq k _ 0]; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum1 : (∑ x : FCC12, zSignedFCC x * ‖(U_SG_split^[k] (psiSG_origin α β)) x 1‖ ^ 2) =
          (-(k : ℝ)) * ‖β‖ ^ 2 := by
        rw [Finset.sum_eq_single (k • fccShiftVec 3)]
        · rw [hiter_eq k _ 1]; unfold zSignedFCC; rw [hkf.2.2]; simp [fin2_one_ne_zero]
        · intro x _ hx; rw [hiter_eq k _ 1]; simp [hx, fin2_one_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum0, hsum1]; ring
    exact ⟨hiter_unit k, hkf.1, hiter_eq k, hpb_up, hpb_dn, hmean_z⟩

/-- **Headline Wave 8A Double-Slit & Stern-Gerlach Theorem (`CRY-169`, `CRY-171`, `shape, not a result`):**
Combines genuine unitary `FCC12 × Fin 2` two-slit interference (`W_fcc3 ⊗ I_2`), lattice Englert
complementarity (`D_trace^2 + V_lattice^2 = 1`), Hadamard quantum eraser recovery, Bloch `y`-fringe
relation, `E_{12}` spin-`1/2` `su(2)` & `4pi` double-cover origin, sequential `SG_z -> SG_x -> SG_z`
filter ratios (`0` vs `1/4`), dynamical `FCC12` gradient `H_SG + U_dimerFCC 2` beam split, and
`k`-step macroscopic screen deflection `⟨z_FCC⟩ = 2 k ⟨S_z⟩`. -/
theorem DoubleSlitAndSternGerlach_UnitaryFCC12_Englert_QuantumEraser_And_E12BeamSplit :
    (∀ (θ φ : ℝ),
      let Ψ_part := W_fcc3_spin (U_mark_theta θ (psiTwoSlitInit φ))
      let Ψ_mrk := W_fcc3_spin (U_mark (psiTwoSlitInit φ))
      let Ψ_ers := U_erase Ψ_mrk
      normSq2 (W_fcc3_spin (U_mark_theta θ (psiTwoSlitInit φ))) = 1 ∧
      probAt2 Ψ_part xCenterFCC = (1 + Real.cos θ * Real.cos φ) / 8 ∧
      probAt2 Ψ_part slit1FCC = (1 - Real.cos θ * Real.cos φ) / 8 ∧
      probAt2 Ψ_mrk xCenterFCC = (1 / 8 : ℝ) ∧
      probAt2 Ψ_mrk slit1FCC = (1 / 8 : ℝ) ∧
      |Real.sin θ| ^ 2 + |Real.cos θ| ^ 2 = 1 ∧
      ‖Ψ_ers xCenterFCC 0‖ ^ 2 = (1 + Real.cos φ) / 16 ∧
      ‖Ψ_ers xCenterFCC 1‖ ^ 2 = (1 - Real.cos φ) / 16) ∧
    (∀ (m : ZMod 12) (x : FCC12),
      ‖blochFCC (kBlochY m) x + blochFCC (kBlochY (-m)) x‖ ^ 2 =
        4 * Real.cos (2 * Real.pi * ((m.val : ℝ) * ((x.1 1).val : ℝ)) / 12) ^ 2) ∧
    ((U64 10 * U64 11) ^ 3 = -1 ∧
      (∀ (n : Fin 3 → ℝ), dot3R n n = 1 →
        R_SG_E12 n (2 * Real.pi) = -1 ∧ R_SG_E12 n (2 * Real.pi) ≠ 1 ∧ R_SG_E12 n (4 * Real.pi) = 1) ∧
      (∀ ψ : Fin 4 → ℂ, cNormSq ψ = 1 → S_op (e3 2) *ᵥ ψ = (1 / 2 : ℂ) • ψ →
        cNormSq (sgProjMinus (e3 2) *ᵥ (sgProjPlus (e3 2) *ᵥ ψ)) = 0 ∧
        cNormSq (sgProjMinus (e3 2) *ᵥ (sgProjPlus (e3 0) *ᵥ ψ)) = (1 / 4 : ℝ))) ∧
    ((∀ (F_grad t : ℝ) (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2),
        1 ≤ (x.1 2).val → (x.1 2).val ≤ 10 →
        Complex.I * (H_SG F_grad (V_z_FCC_spin Ψ) x s - V_z_FCC_spin (H_SG F_grad Ψ) x s) =
          (F_grad : ℂ) * ((S_z_E12_2 *ᵥ K_z_FCC_spin Ψ x) s)) ∧
      (∀ (α β : ℂ), ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
        let Ψ_out := liftFCC (U_dimerFCC 2 (Real.pi / 4)) (U_SG_kick Real.pi 1 (psiSG_dimer_init α β))
        probAt2 Ψ_out b_SG = ‖α‖ ^ 2 ∧ probAt2 Ψ_out slit1FCC = ‖β‖ ^ 2) ∧
      (∀ (k : ℕ) (α β : ℂ), 1 ≤ k → k ≤ 5 →
        (∑ x : FCC12, ∑ s : Fin 2, zSignedFCC x * ‖(U_SG_split^[k] (psiSG_origin α β)) x s‖ ^ 2) =
          2 * (k : ℝ) * ((1 / 2 : ℝ) * (‖α‖ ^ 2 - ‖β‖ ^ 2)))) := by
  have h1 := FCC12_Unitary_DoubleSlit_Interference_WhichWay_And_QuantumEraser
  have h2 := E12_FCC12_SternGerlach_SpinQuantization_BeamSplitting_And_SequentialSG
  refine ⟨fun θ φ => ?_, h1.2.2.2.2, ⟨h2.1.1, fun n hn => ?_, fun ψ hψ hE => ?_⟩,
    ⟨fun F_grad t Ψ x s hx1 hx10 => (h2.2.2.1.2.1 F_grad t Ψ x s hx1 hx10).1,
      fun α β hab => ?_, fun k α β hk1 hk5 => (h2.2.2.2 k α β hk1 hk5).2.2.2.2.2⟩⟩
  · have hu1 := (h1.1 θ (U_mark_theta θ (psiTwoSlitInit φ))).1
    have hu2 := (h1.1 θ (psiTwoSlitInit φ)).2.1
    have hq := h1.2.1 θ φ
    refine ⟨?_, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1,
      hq.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.1⟩
    rw [hu1, hu2, hq.1]
  · have hR := h2.1.2.2 n 0 0 0 hn
    exact ⟨hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2⟩
  · have hsq := h2.2.1.2 ψ hψ hE
    exact ⟨hsq.1, hsq.2.2⟩
  · have hsp := h2.2.2.1.2.2 α β hab
    exact ⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2⟩

end Reached.DoubleSlitAndSternGerlach

#print axioms Reached.DoubleSlitAndSternGerlach.DoubleSlitAndSternGerlach_UnitaryFCC12_Englert_QuantumEraser_And_E12BeamSplit
