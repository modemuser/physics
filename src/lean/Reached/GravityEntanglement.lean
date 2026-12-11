import Mathlib
import Physics.SpaceTime.BellAndSpeedLimit
import Physics.SpaceTime.Core
import Reached.SternGerlachAndNoSignalling
import Reached.NewtonAndRedshift
import Reached.DoubleSlitAndSternGerlach

/-!
# Gravitational Entanglement (`CRY-099` / `QUA-042`): BMV Spatial-Superposition Phase, Reduced Purity `(3 + cos Δφ) / 4`, Non-Separability, Bell-CHSH `2√2`, and `FCC12` Discrete Poisson Entanglement

**Records:** CRY-099, CRY-445
**Shows:**
- **`BMV_GravitationalPhase_ReducedDensityPurity_And_CHSHViolation` (`CRY-099` continuum + quantum info):**
- Two masses `m_A, m_B > 0` prepared in spatial two-branch superpositions `(|L⟩ + |R⟩)/√2` (arm separation `d > 0`, center separation `D > d`, branch distances `d_LL = d_RR = D`, `d_LR = D + d`, `d_RL = D - d > 0`) accumulate gravitational phases `φ_ab = -τ * m_A * Phi_N G m_B d_ab = G * m_A * m_B * τ / d_ab` (`hbar =.
- Unitary diagonal operator `U_grav_BMV` conserves `c Norm Sq` (`‖ψ_BMV‖^2 = 1`) and induces nonzero entangling phase `Δφ = φ_LR + φ_RL - φ_LL - φ_RR = G * m_A * m_B * τ * (2 * d^2 / (D * (D^2 - d^2))) > 0`.
- Exact `2 × 2` reduced density matrix `ρ_A = partialTraceB (rhoPure ψ_BMV)` (`SternGerlachAndNoSignalling`) is Hermitian, unit-trace (`1`), has exact purity `Tr(ρ_A^2) = (3 + cos Δφ) / 4` (`= 1` iff `cos Δφ = 1`, `< 1` iff `cos Δφ < 1`, and maximally mixed `(1/2) • 1` with purity `1/2` at `Δφ = π`).
- Exact non-separability: `ψ_BMV` is a product state `u ⊗ v` iff `cexp(i Δφ) = 1` (so strictly non-separable whenever `0 < Δφ < 2π`).
**Does not show:**
- Uses static Newtonian `Phi_N` and periodic `FCC12` `Phi_FCC` as quantum two-body diagonal phase generators rather than deriving causal retarded entanglement mediated by quantized linearized graviton Fock modes (`GravitationalWaves.lean`).
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/GravityEntanglement] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.GravityEntanglement

open Matrix BigOperators
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.BellAndSpeedLimit
open Physics.SpaceTime.Core
open Reached.SternGerlachAndNoSignalling
open Reached.NewtonAndRedshift
open Reached.DoubleSlitAndSternGerlach

/-! ## §0 Common Complex Phase, Pure-State Density, and Diagonal Unitary Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma inv_sqrt2_sq_c :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma cstar_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma cstar_cexp_real_I (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · simp only [Complex.star_def, Complex.conj_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma cexp_real_I_mul (x y : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma cstar_cexp_mul_cexp (x y : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp (((y - x : ℝ) : ℂ) * Complex.I) := by
  rw [cstar_cexp_real_I, cexp_real_I_mul]; congr 2; push_cast; ring

private lemma cexp_triple_re (a b c : ℝ) :
    (star (Complex.exp ((a : ℂ) * Complex.I)) *
      (Complex.exp ((b : ℂ) * Complex.I) * Complex.exp ((c : ℂ) * Complex.I))).re =
    Real.cos (b + c - a) := by
  rw [cexp_real_I_mul, cstar_cexp_mul_cexp, Complex.exp_ofReal_mul_I_re]

private lemma cexp_quad_re (s a b c : ℝ) :
    (star ((1 / 2 : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) *
      ((s : ℂ) * Complex.exp ((b : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) * Complex.exp ((c : ℂ) * Complex.I)))).re =
    (s / 4 : ℝ) * Real.cos (b + c - a) := by
  have hmul : star ((1 / 2 : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) *
      ((s : ℂ) * Complex.exp ((b : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) * Complex.exp ((c : ℂ) * Complex.I))) =
      ((s / 4 : ℝ) : ℂ) * (star (Complex.exp ((a : ℂ) * Complex.I)) *
        (Complex.exp ((b : ℂ) * Complex.I) * Complex.exp ((c : ℂ) * Complex.I))) := by
    simp only [star_mul', show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp [map_ofNat]]
    push_cast; ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cexp_triple_re]

private lemma cexp_quad_re_pos (a b c : ℝ) :
    (star ((1 / 2 : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) *
      (Complex.exp ((b : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) * Complex.exp ((c : ℂ) * Complex.I)))).re =
    (1 / 4 : ℝ) * Real.cos (b + c - a) := by
  have h := cexp_quad_re 1 a b c
  rw [Complex.ofReal_one, one_mul] at h
  exact h

private lemma cexp_quad_re_neg (a b c : ℝ) :
    (star ((1 / 2 : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) *
      (-(Complex.exp ((b : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) * Complex.exp ((c : ℂ) * Complex.I))))).re =
    -(1 / 4 : ℝ) * Real.cos (b + c - a) := by
  have h := cexp_quad_re (-1) a b c
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_mul] at h
  linarith [h]

private lemma cexp_add_cexp_neg (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (((-x : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.ofReal_re]; ring
  · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.ofReal_im]; ring

private lemma cInner_self_eq' {n : Type*} [Fintype n] (u : n → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private lemma expVal_add {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (ψ : n → ℂ) :
    expVal (A + B) ψ = expVal A ψ + expVal B ψ := by
  unfold expVal cInner
  simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]

private lemma expVal_sub {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (ψ : n → ℂ) :
    expVal (A - B) ψ = expVal A ψ - expVal B ψ := by
  unfold expVal cInner
  simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]

private lemma expVal_smul_real {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℂ) (ψ : n → ℂ) :
    expVal ((c : ℂ) • A) ψ = c * expVal A ψ := by
  unfold expVal cInner
  rw [Matrix.smul_mulVec]
  have hsum : (∑ i : n, star (ψ i) * ((c : ℂ) • (A *ᵥ ψ)) i) =
      (c : ℂ) * ∑ i : n, star (ψ i) * (A *ᵥ ψ) i := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma cos_lt_one_and_sin_half_pos_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    Real.cos θ < 1 ∧ 0 < Real.sin (θ / 2) ∧ Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := by
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    linarith [h2, Real.cos_sq_add_sin_sq (θ / 2)]
  have hlt : Real.cos θ < 1 := by nlinarith [sq_pos_of_pos hsin]
  refine ⟨hlt, hsin, fun h => ?_⟩
  have hre := congrArg Complex.re h
  simp only [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  linarith

/-- Pure-state density matrix `|ψ⟩⟨ψ|` (`Matrix.vecMulVec ψ (star ψ)`). -/
def rhoPure {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)

private lemma rhoPure_herm {n : Type*} (ψ : n → ℂ) : (rhoPure ψ)ᴴ = rhoPure ψ := by
  ext i j; simp [rhoPure, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma rhoPure_trace {n : Type*} [Fintype n] (ψ : n → ℂ) :
    Matrix.trace (rhoPure ψ) = ((cNormSq ψ : ℝ) : ℂ) := by
  rw [← cInner_self_eq']
  simp [rhoPure, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, cInner, mul_comm]

/-- Diagonal phase unitary `diag(exp(i φ p))` on `n → ℂ`. -/
noncomputable def diagPhaseOp {n : Type*} [Fintype n] [DecidableEq n] (φ : n → ℝ) :
    Matrix n n ℂ :=
  Matrix.diagonal fun p => Complex.exp ((φ p : ℂ) * Complex.I)

private lemma diagPhaseOp_unitary {n : Type*} [Fintype n] [DecidableEq n] (φ : n → ℝ) :
    (diagPhaseOp φ)ᴴ * diagPhaseOp φ = 1 ∧ diagPhaseOp φ * (diagPhaseOp φ)ᴴ = 1 := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagPhaseOp, Matrix.diagonal_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · rw [hij, if_pos rfl, if_pos rfl, cstar_cexp_mul_cexp, sub_self,
          Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      · rw [if_pos rfl, if_neg hij, if_neg hij, mul_zero]
    · intro k _ hki
      rw [if_neg hki, star_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagPhaseOp, Matrix.diagonal_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · rw [hij, if_pos rfl, if_pos rfl, mul_comm, cstar_cexp_mul_cexp, sub_self,
          Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      · rw [if_pos rfl, if_neg (Ne.symm hij), if_neg hij, star_zero, mul_zero]
    · intro k _ hki
      rw [if_neg (Ne.symm hki), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma diagPhaseOp_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (φ : n → ℝ) (ψ : n → ℂ) (p : n) :
    (diagPhaseOp φ *ᵥ ψ) p = Complex.exp ((φ p : ℂ) * Complex.I) * ψ p := by
  simp only [Matrix.mulVec, dotProduct, diagPhaseOp, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Ne.symm hqp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma diagPhaseOp_normSq {n : Type*} [Fintype n] [DecidableEq n]
    (φ : n → ℝ) (ψ : n → ℂ) :
    cNormSq (diagPhaseOp φ *ᵥ ψ) = cNormSq ψ := by
  unfold cNormSq
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [diagPhaseOp_mulVec, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]


/-! ## §1 General 4-Branch Phase-Entangled Qubit Pair: Purity `(3 + cos Δφ) / 4`, Non-Separability, & Pauli CHSH Witness -/

/-- Equal two-branch superposition `(|0⟩ + |1⟩) / √2` on `Fin 2`. -/
noncomputable def psiPlus2 : Fin 2 → ℂ := fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- Product initial state `((|0⟩ + |1⟩) / √2) ⊗ ((|0⟩ + |1⟩) / √2)` on `Fin 2 × Fin 2`. -/
noncomputable def psiPlusPair : Fin 2 × Fin 2 → ℂ := vecKron psiPlus2 psiPlus2

/-- Entangling four-branch phase combination `Δφ = φ_01 + φ_10 - φ_00 - φ_11`. -/
def deltaPhi4 (φ : Fin 2 × Fin 2 → ℝ) : ℝ :=
  φ (0, 1) + φ (1, 0) - φ (0, 0) - φ (1, 1)

/-- Phase-evolved two-qubit state `diag(exp(i φ)) *ᵥ psiPlusPair`. -/
noncomputable def psi4Phase (φ : Fin 2 × Fin 2 → ℝ) : Fin 2 × Fin 2 → ℂ :=
  diagPhaseOp φ *ᵥ psiPlusPair

/-- Equatorial Pauli observable `cos θ σ_1 + sin θ σ_2` extracted from `Part3`'s `weylPauli2`. -/
noncomputable def sigXY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • weylPauli2 1 + (Real.sin θ : ℂ) • weylPauli2 2

/-- Linear equatorial Pauli combination `c σ_XY(θ) + d σ_XY(θ + π/2)` (`c^2 + d^2 = 1`). -/
noncomputable def sigMix (c d θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (c : ℂ) • sigXY θ + (d : ℂ) • sigXY (θ + Real.pi / 2)

/-- Alice's CHSH observable `A_0` on `Fin 2` adapted to phases `φ`. -/
noncomputable def bmvA0 (φ : Fin 2 × Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sigXY ((φ (1, 0) - φ (0, 0)) - deltaPhi4 φ / 2)

/-- Alice's CHSH observable `A_1 = σ_3` on `Fin 2` (`weylPauli2 0`). -/
noncomputable def bmvA1 : Matrix (Fin 2) (Fin 2) ℂ := weylPauli2 0

/-- Bob's CHSH observable `B_0` on `Fin 2` adapted to phases `φ`. -/
noncomputable def bmvB0 (φ : Fin 2 × Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s := Real.sin (deltaPhi4 φ / 2)
  let r := Real.sqrt (1 + s ^ 2)
  sigMix (1 / r) (s / r) ((φ (0, 1) - φ (0, 0)) - deltaPhi4 φ / 2)

/-- Bob's CHSH observable `B_1` on `Fin 2` adapted to phases `φ`. -/
noncomputable def bmvB1 (φ : Fin 2 × Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s := Real.sin (deltaPhi4 φ / 2)
  let r := Real.sqrt (1 + s ^ 2)
  sigMix (1 / r) (-(s / r)) ((φ (0, 1) - φ (0, 0)) - deltaPhi4 φ / 2)

private lemma weylPauli2_0_val : weylPauli2 0 = ![![(1 : ℂ), 0], ![0, -1]] :=
  CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1.2.2.2.1

private lemma weylPauli2_1_val : weylPauli2 1 = ![![(0 : ℂ), 1], ![1, 0]] :=
  CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1.2.2.2.2.1

private lemma weylPauli2_2_val : weylPauli2 2 = ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]] :=
  CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1.2.2.2.2.2

private lemma weylPauli2_0_herm_sq : (weylPauli2 0)ᴴ = weylPauli2 0 ∧ weylPauli2 0 * weylPauli2 0 = 1 := by
  have hz00 : weylPauli2 0 0 0 = 1 := by rw [weylPauli2_0_val]; simp
  have hz01 : weylPauli2 0 0 1 = 0 := by rw [weylPauli2_0_val]; simp
  have hz10 : weylPauli2 0 1 0 = 0 := by rw [weylPauli2_0_val]; simp
  have hz11 : weylPauli2 0 1 1 = -1 := by rw [weylPauli2_0_val]; simp
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [hz00, hz01, hz10, hz11, star_one, star_zero, star_neg]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [hz00, hz01, hz10, hz11, fin2_one_ne_zero, fin2_one_ne_zero.symm, ↓reduceIte] <;> norm_num

private lemma sigXY_apply (θ : ℝ) :
    sigXY θ 0 0 = 0 ∧
    sigXY θ 0 1 = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ∧
    sigXY θ 1 0 = Complex.exp ((θ : ℂ) * Complex.I) ∧
    sigXY θ 1 1 = 0 := by
  have hp100 : weylPauli2 1 0 0 = 0 := by rw [weylPauli2_1_val]; simp
  have hp101 : weylPauli2 1 0 1 = 1 := by rw [weylPauli2_1_val]; simp
  have hp110 : weylPauli2 1 1 0 = 1 := by rw [weylPauli2_1_val]; simp
  have hp111 : weylPauli2 1 1 1 = 0 := by rw [weylPauli2_1_val]; simp
  have hp200 : weylPauli2 2 0 0 = 0 := by rw [weylPauli2_2_val]; simp
  have hp201 : weylPauli2 2 0 1 = -Complex.I := by rw [weylPauli2_2_val]; simp
  have hp210 : weylPauli2 2 1 0 = Complex.I := by rw [weylPauli2_2_val]; simp
  have hp211 : weylPauli2 2 1 1 = 0 := by rw [weylPauli2_2_val]; simp
  unfold sigXY
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hp100, hp200, mul_zero, add_zero]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hp101, hp201, mul_one]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hp110, hp210, mul_one]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_im]
      ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hp111, hp211, mul_zero, add_zero]

private lemma sigMix_apply (c d θ : ℝ) :
    sigMix c d θ 0 0 = 0 ∧
    sigMix c d θ 0 1 = ((c : ℂ) - Complex.I * (d : ℂ)) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ∧
    sigMix c d θ 1 0 = ((c : ℂ) + Complex.I * (d : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ∧
    sigMix c d θ 1 1 = 0 := by
  have h0 := sigXY_apply θ
  have h1 := sigXY_apply (θ + Real.pi / 2)
  have hexp_pos : Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
  have hexp_neg : Complex.exp (((-(θ + Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      -Complex.I * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
  unfold sigMix
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0.1, h1.1, mul_zero, add_zero]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0.2.1, h1.2.1, hexp_neg]; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0.2.2.1, h1.2.2.1, hexp_pos]; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0.2.2.2, h1.2.2.2, mul_zero, add_zero]

private lemma sigMix_herm_and_sq (c d θ : ℝ) (hcd : c ^ 2 + d ^ 2 = 1) :
    (sigMix c d θ)ᴴ = sigMix c d θ ∧ sigMix c d θ * sigMix c d θ = 1 := by
  obtain ⟨m00, m01, m10, m11⟩ := sigMix_apply c d θ
  have hh : (sigMix c d θ)ᴴ = sigMix c d θ := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp only [Matrix.conjTranspose_apply, m00, star_zero]
    · simp only [Matrix.conjTranspose_apply, m10, m01, star_mul', star_add, cstar_ofReal,
        Complex.star_def, Complex.conj_I]
      rw [← Complex.star_def, cstar_cexp_real_I]; ring
    · simp only [Matrix.conjTranspose_apply, m01, m10, star_mul', star_sub, cstar_ofReal,
        Complex.star_def, Complex.conj_I]
      rw [← Complex.star_def, cstar_cexp_real_I, show -(-θ) = θ by ring]; ring
    · simp only [Matrix.conjTranspose_apply, m11, star_zero]
  have hprod : (((c : ℂ) - Complex.I * (d : ℂ)) * ((c : ℂ) + Complex.I * (d : ℂ))) = 1 := by
    have hcdC : (c : ℂ) * (c : ℂ) + (d : ℂ) * (d : ℂ) = 1 := by exact_mod_cast (by nlinarith : c * c + d * d = 1)
    calc ((c : ℂ) - Complex.I * (d : ℂ)) * ((c : ℂ) + Complex.I * (d : ℂ))
        = (c : ℂ) * (c : ℂ) - (Complex.I * Complex.I) * ((d : ℂ) * (d : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; linear_combination hcdC
  have hexp : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [cexp_real_I_mul, neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hsq : sigMix c d θ * sigMix c d θ = 1 := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, m00, m01, m10, m11,
        mul_zero, zero_add, ↓reduceIte]
      linear_combination (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) * hprod + hexp
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, m00, m01, m10, m11,
        mul_zero, zero_mul, add_zero, fin2_one_ne_zero.symm, ↓reduceIte]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, m00, m01, m10, m11,
        mul_zero, zero_mul, add_zero, fin2_one_ne_zero, ↓reduceIte]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, m00, m01, m10, m11,
        mul_zero, add_zero, ↓reduceIte]
      linear_combination (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) * hprod + hexp
  exact ⟨hh, hsq⟩

private lemma sigXY_herm_and_sq (θ : ℝ) :
    (sigXY θ)ᴴ = sigXY θ ∧ sigXY θ * sigXY θ = 1 := by
  rw [show sigXY θ = sigMix 1 0 θ by unfold sigMix; simp]
  exact sigMix_herm_and_sq 1 0 θ (by norm_num)

private lemma bmvObs_herm_sq (φ : Fin 2 × Fin 2 → ℝ) :
    ((bmvA0 φ)ᴴ = bmvA0 φ ∧ bmvA0 φ * bmvA0 φ = 1) ∧
    (bmvA1ᴴ = bmvA1 ∧ bmvA1 * bmvA1 = 1) ∧
    ((bmvB0 φ)ᴴ = bmvB0 φ ∧ bmvB0 φ * bmvB0 φ = 1) ∧
    ((bmvB1 φ)ᴴ = bmvB1 φ ∧ bmvB1 φ * bmvB1 φ = 1) := by
  set s := Real.sin (deltaPhi4 φ / 2)
  set r := Real.sqrt (1 + s ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hcd_pos : (1 / r) ^ 2 + (s / r) ^ 2 = 1 := by field_simp [hr_pos.ne']; nlinarith [hr_sq]
  have hcd_neg : (1 / r) ^ 2 + (-(s / r)) ^ 2 = 1 := by nlinarith [hcd_pos]
  exact ⟨sigXY_herm_and_sq _, weylPauli2_0_herm_sq,
    sigMix_herm_and_sq (1 / r) (s / r) _ hcd_pos,
    sigMix_herm_and_sq (1 / r) (-(s / r)) _ hcd_neg⟩

private lemma psi4Phase_apply (φ : Fin 2 × Fin 2 → ℝ) (p : Fin 2 × Fin 2) :
    psi4Phase φ p = (1 / 2 : ℂ) * Complex.exp ((φ p : ℂ) * Complex.I) := by
  unfold psi4Phase; rw [diagPhaseOp_mulVec]
  unfold psiPlusPair vecKron psiPlus2
  rw [inv_sqrt2_sq_c]; ring

private lemma psi4Phase_normSq (φ : Fin 2 × Fin 2 → ℝ) :
    cNormSq (psi4Phase φ) = 1 := by
  rw [psi4Phase, diagPhaseOp_normSq]
  unfold cNormSq
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hpt : ∀ p : Fin 2 × Fin 2, ‖psiPlusPair p‖ ^ 2 = (1 / 4 : ℝ) := fun _ => by
    unfold psiPlusPair vecKron psiPlus2
    rw [inv_sqrt2_sq_c]
    norm_num
  rw [hpt, hpt, hpt, hpt]
  norm_num

private lemma psi4Phase_reduced_props (φ : Fin 2 × Fin 2 → ℝ) :
    let ρ_A := partialTraceB (rhoPure (psi4Phase φ))
    ρ_Aᴴ = ρ_A ∧
    Matrix.trace ρ_A = 1 ∧
    ρ_A 0 0 = (1 / 2 : ℂ) ∧
    ρ_A 1 1 = (1 / 2 : ℂ) ∧
    Matrix.trace (ρ_A * ρ_A) = (((3 + Real.cos (deltaPhi4 φ)) / 4 : ℝ) : ℂ) ∧
    (Matrix.trace (ρ_A * ρ_A)).re = (3 + Real.cos (deltaPhi4 φ)) / 4 ∧
    ((Matrix.trace (ρ_A * ρ_A)).re = 1 ↔ Real.cos (deltaPhi4 φ) = 1) ∧
    ((Matrix.trace (ρ_A * ρ_A)).re < 1 ↔ Real.cos (deltaPhi4 φ) < 1) ∧
    (Complex.exp ((deltaPhi4 φ : ℂ) * Complex.I) = -1 →
      ρ_A = (1 / 2 : ℂ) • 1 ∧ (Matrix.trace (ρ_A * ρ_A)).re = (1 / 2 : ℝ)) := by
  intro ρ_A
  have hno := CleanCrystal_BipartiteNoSignalling_PartialTrace_E12AndQubit.1 (rhoPure (psi4Phase φ))
  have hh : ρ_Aᴴ = ρ_A := (hno.1 (rhoPure_herm (psi4Phase φ))).1
  have htr : Matrix.trace ρ_A = 1 := by
    rw [hno.2.1.1, rhoPure_trace, psi4Phase_normSq, Complex.ofReal_one]
  have hterm : ∀ a b : ℝ,
      ((1 / 2 : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) *
        star ((1 / 2 : ℂ) * Complex.exp ((b : ℂ) * Complex.I)) =
      (1 / 4 : ℂ) * Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) := by
    intro a b
    rw [star_mul', show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp [map_ofNat],
      ← cstar_cexp_mul_cexp b a]
    ring
  have hpt_entry : ∀ i j : Fin 2,
      ρ_A i j = (1 / 4 : ℂ) *
        (Complex.exp (((φ (i, 0) - φ (j, 0) : ℝ) : ℂ) * Complex.I) +
         Complex.exp (((φ (i, 1) - φ (j, 1) : ℝ) : ℂ) * Complex.I)) := by
    intro i j
    simp only [ρ_A, partialTraceB, Matrix.of_apply, rhoPure, Matrix.vecMulVec_apply,
      Pi.star_apply, Fin.sum_univ_two, psi4Phase_apply, hterm]
    ring
  have h00 : ρ_A 0 0 = (1 / 2 : ℂ) := by
    rw [hpt_entry]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    norm_num
  have h11 : ρ_A 1 1 = (1 / 2 : ℂ) := by
    rw [hpt_entry]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    norm_num
  have h01_mul_10 : ρ_A 0 1 * ρ_A 1 0 = (((1 + Real.cos (deltaPhi4 φ)) / 8 : ℝ) : ℂ) := by
    rw [hpt_entry 0 1, hpt_entry 1 0]
    have hm1 : Complex.exp (((φ (0, 0) - φ (1, 0) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((φ (1, 0) - φ (0, 0) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [cexp_real_I_mul, show φ (0, 0) - φ (1, 0) + (φ (1, 0) - φ (0, 0)) = 0 by ring,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have hm2 : Complex.exp (((φ (0, 1) - φ (1, 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((φ (1, 1) - φ (0, 1) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [cexp_real_I_mul, show φ (0, 1) - φ (1, 1) + (φ (1, 1) - φ (0, 1)) = 0 by ring,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have hc1 : Complex.exp (((φ (0, 0) - φ (1, 0) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((φ (1, 1) - φ (0, 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-deltaPhi4 φ : ℝ) : ℂ) * Complex.I) := by
      rw [cexp_real_I_mul]; congr 2; unfold deltaPhi4; push_cast; ring
    have hc2 : Complex.exp (((φ (0, 1) - φ (1, 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((φ (1, 0) - φ (0, 0) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((deltaPhi4 φ : ℂ) * Complex.I) := by
      rw [cexp_real_I_mul]; congr 2; unfold deltaPhi4; push_cast; ring
    calc _ = (1 / 16 : ℂ) *
          ((Complex.exp (((φ (0, 0) - φ (1, 0) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((φ (1, 0) - φ (0, 0) : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((φ (0, 1) - φ (1, 1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((φ (1, 1) - φ (0, 1) : ℝ) : ℂ) * Complex.I)) +
           (Complex.exp (((φ (0, 1) - φ (1, 1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((φ (1, 0) - φ (0, 0) : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((φ (0, 0) - φ (1, 0) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((φ (1, 1) - φ (0, 1) : ℝ) : ℂ) * Complex.I))) := by ring
      _ = (1 / 16 : ℂ) * ((1 + 1) + ((2 * Real.cos (deltaPhi4 φ) : ℝ) : ℂ)) := by
          rw [hm1, hm2, hc1, hc2, cexp_add_cexp_neg]
      _ = (((1 + Real.cos (deltaPhi4 φ)) / 8 : ℝ) : ℂ) := by push_cast; ring
  have htr_sq : Matrix.trace (ρ_A * ρ_A) = (((3 + Real.cos (deltaPhi4 φ)) / 4 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, h11, mul_comm (ρ_A 1 0) (ρ_A 0 1), h01_mul_10]; push_cast; ring
  have htr_re : (Matrix.trace (ρ_A * ρ_A)).re = (3 + Real.cos (deltaPhi4 φ)) / 4 := by
    rw [htr_sq, Complex.ofReal_re]
  refine ⟨hh, htr, h00, h11, htr_sq, htr_re,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, fun hpi => ?_⟩
  have hcos_neg1 : Real.cos (deltaPhi4 φ) = -1 := by
    have hre := congrArg Complex.re hpi
    simpa [Complex.exp_ofReal_mul_I_re] using hre
  have h01_zero : ρ_A 0 1 = 0 := by
    rw [hpt_entry 0 1]
    have hfac : Complex.exp (((φ (0, 1) - φ (1, 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((φ (0, 0) - φ (1, 0) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((deltaPhi4 φ : ℂ) * Complex.I) := by
      rw [cexp_real_I_mul]; congr 2; unfold deltaPhi4; push_cast; ring
    rw [hfac, hpi]; ring
  have h10_zero : ρ_A 1 0 = 0 := by
    have h := congrFun (congrFun hh 1) 0
    simpa [Matrix.conjTranspose_apply, h01_zero] using h.symm
  refine ⟨?_, by rw [htr_re, hcos_neg1]; norm_num⟩
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simp only [h00, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
  · simp only [h01_zero, Matrix.smul_apply, Matrix.one_apply, fin2_one_ne_zero.symm, ↓reduceIte,
      smul_eq_mul, mul_zero]
  · simp only [h10_zero, Matrix.smul_apply, Matrix.one_apply, fin2_one_ne_zero, ↓reduceIte,
      smul_eq_mul, mul_zero]
  · simp only [h11, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]

private lemma psi4Phase_purity (φ : Fin 2 × Fin 2 → ℝ) :
    Matrix.trace (partialTraceB (rhoPure (psi4Phase φ)) *
      partialTraceB (rhoPure (psi4Phase φ))) =
    (((3 + Real.cos (deltaPhi4 φ)) / 4 : ℝ) : ℂ) :=
  (psi4Phase_reduced_props φ).2.2.2.2.1

private lemma psi4Phase_separable_iff (φ : Fin 2 × Fin 2 → ℝ) :
    (∃ u v : Fin 2 → ℂ, psi4Phase φ = vecKron u v) ↔
      Complex.exp ((deltaPhi4 φ : ℂ) * Complex.I) = 1 := by
  constructor
  · rintro ⟨u, v, huv⟩
    have hdet : psi4Phase φ (0, 0) * psi4Phase φ (1, 1) = psi4Phase φ (0, 1) * psi4Phase φ (1, 0) := by
      rw [huv]; unfold vecKron; ring
    rw [psi4Phase_apply, psi4Phase_apply, psi4Phase_apply, psi4Phase_apply] at hdet
    have hexp_eq : Complex.exp (((φ (0, 0) + φ (1, 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((φ (0, 1) + φ (1, 0) : ℝ) : ℂ) * Complex.I) := by
      apply mul_left_cancel₀ (by norm_num : (1 / 4 : ℂ) ≠ 0)
      calc (1 / 4 : ℂ) * Complex.exp (((φ (0, 0) + φ (1, 1) : ℝ) : ℂ) * Complex.I)
          = ((1 / 2 : ℂ) * Complex.exp ((φ (0, 0) : ℂ) * Complex.I)) *
              ((1 / 2 : ℂ) * Complex.exp ((φ (1, 1) : ℂ) * Complex.I)) := by
              rw [← cexp_real_I_mul]; ring
        _ = ((1 / 2 : ℂ) * Complex.exp ((φ (0, 1) : ℂ) * Complex.I)) *
              ((1 / 2 : ℂ) * Complex.exp ((φ (1, 0) : ℂ) * Complex.I)) := hdet
        _ = (1 / 4 : ℂ) * Complex.exp (((φ (0, 1) + φ (1, 0) : ℝ) : ℂ) * Complex.I) := by
              rw [← cexp_real_I_mul]; ring
    have hmul := congrArg (fun z => star (Complex.exp (((φ (0, 0) + φ (1, 1) : ℝ) : ℂ) * Complex.I)) * z) hexp_eq
    rw [cstar_cexp_mul_cexp, cstar_cexp_mul_cexp, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hmul
    rw [show φ (0, 1) + φ (1, 0) - (φ (0, 0) + φ (1, 1)) = deltaPhi4 φ by unfold deltaPhi4; ring] at hmul
    exact hmul.symm
  · intro h1
    let u : Fin 2 → ℂ := fun a =>
      if a = 0 then (1 / 2 : ℂ) * Complex.exp ((φ (0, 0) : ℂ) * Complex.I)
      else (1 / 2 : ℂ) * Complex.exp ((φ (1, 0) : ℂ) * Complex.I)
    let v : Fin 2 → ℂ := fun b =>
      if b = 0 then 1 else Complex.exp (((φ (0, 1) - φ (0, 0) : ℝ) : ℂ) * Complex.I)
    refine ⟨u, v, ?_⟩
    ext p; rcases p with ⟨a, b⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · simp only [psi4Phase_apply, vecKron, u, v, ↓reduceIte, mul_one]
    · simp only [psi4Phase_apply, vecKron, u, v, ↓reduceIte, fin2_one_ne_zero, mul_assoc, cexp_real_I_mul]
      congr 2; push_cast; ring
    · simp only [psi4Phase_apply, vecKron, u, v, ↓reduceIte, fin2_one_ne_zero, mul_one]
    · simp only [psi4Phase_apply, vecKron, u, v, ↓reduceIte, fin2_one_ne_zero, mul_assoc, cexp_real_I_mul]
      have h11 : Complex.exp (((φ (1, 0) + (φ (0, 1) - φ (0, 0)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((φ (1, 1) : ℂ) * Complex.I) := by
        calc _ = Complex.exp (((deltaPhi4 φ + φ (1, 1) : ℝ) : ℂ) * Complex.I) := by
              congr 2; unfold deltaPhi4; push_cast; ring
          _ = Complex.exp ((deltaPhi4 φ : ℂ) * Complex.I) * Complex.exp ((φ (1, 1) : ℂ) * Complex.I) := by
              rw [cexp_real_I_mul]
          _ = Complex.exp ((φ (1, 1) : ℂ) * Complex.I) := by rw [h1, one_mul]
      rw [h11]

private lemma expVal_Z_sigXY (φ : Fin 2 × Fin 2 → ℝ) (θ : ℝ) :
    expVal (weylPauli2 0 ⊗ₖ sigXY θ) (psi4Phase φ) =
      (1 / 2 : ℝ) * Real.cos (φ (0, 1) - φ (0, 0) - θ) -
        (1 / 2 : ℝ) * Real.cos (φ (1, 1) - φ (1, 0) - θ) := by
  have hz00 : weylPauli2 0 0 0 = 1 := by rw [weylPauli2_0_val]; simp
  have hz01 : weylPauli2 0 0 1 = 0 := by rw [weylPauli2_0_val]; simp
  have hz10 : weylPauli2 0 1 0 = 0 := by rw [weylPauli2_0_val]; simp
  have hz11 : weylPauli2 0 1 1 = -1 := by rw [weylPauli2_0_val]; simp
  obtain ⟨s00, s01, s10, s11⟩ := sigXY_apply θ
  unfold expVal cInner
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, psi4Phase_apply, hz00, hz01, hz10, hz11, s00, s01, s10, s11,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_one_mul, neg_mul]
  rw [Complex.add_re, Complex.add_re, Complex.add_re,
      cexp_quad_re_pos (φ (0, 0)) (-θ) (φ (0, 1)),
      cexp_quad_re_pos (φ (0, 1)) θ (φ (0, 0)),
      cexp_quad_re_neg (φ (1, 0)) (-θ) (φ (1, 1)),
      cexp_quad_re_neg (φ (1, 1)) θ (φ (1, 0))]
  rw [show θ + φ (0, 0) - φ (0, 1) = -(-θ + φ (0, 1) - φ (0, 0)) by ring,
      show θ + φ (1, 0) - φ (1, 1) = -(-θ + φ (1, 1) - φ (1, 0)) by ring,
      Real.cos_neg, Real.cos_neg,
      show -θ + φ (0, 1) - φ (0, 0) = φ (0, 1) - φ (0, 0) - θ by ring,
      show -θ + φ (1, 1) - φ (1, 0) = φ (1, 1) - φ (1, 0) - θ by ring]
  ring

private lemma expVal_sigXY_sigXY (φ : Fin 2 × Fin 2 → ℝ) (θA θB : ℝ) :
    expVal (sigXY θA ⊗ₖ sigXY θB) (psi4Phase φ) =
      (1 / 2 : ℝ) * Real.cos (φ (1, 1) - φ (0, 0) - θA - θB) +
        (1 / 2 : ℝ) * Real.cos (φ (1, 0) - φ (0, 1) - θA + θB) := by
  obtain ⟨a00, a01, a10, a11⟩ := sigXY_apply θA
  obtain ⟨b00, b01, b10, b11⟩ := sigXY_apply θB
  unfold expVal cInner
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, psi4Phase_apply, a00, a01, a10, a11, b00, b01, b10, b11,
    zero_mul, mul_zero, add_zero, zero_add]
  have hterm : ∀ (p q : Fin 2 × Fin 2) (tA tB : ℝ),
      (star ((1 / 2 : ℂ) * Complex.exp ((φ p : ℂ) * Complex.I)) *
        (Complex.exp ((tA : ℂ) * Complex.I) * Complex.exp ((tB : ℂ) * Complex.I) *
          ((1 / 2 : ℂ) * Complex.exp ((φ q : ℂ) * Complex.I)))).re =
      (1 / 4 : ℝ) * Real.cos (φ q + tA + tB - φ p) := by
    intro p q tA tB
    have hq := cexp_quad_re_pos (φ p) (tA + tB) (φ q)
    rw [← cexp_real_I_mul, show tA + tB + φ q - φ p = φ q + tA + tB - φ p by ring] at hq
    exact hq
  rw [Complex.add_re, Complex.add_re, Complex.add_re,
      hterm (0, 0) (1, 1) (-θA) (-θB), hterm (0, 1) (1, 0) (-θA) θB,
      hterm (1, 0) (0, 1) θA (-θB), hterm (1, 1) (0, 0) θA θB]
  rw [show φ (0, 1) + θA + -θB - φ (1, 0) = -(φ (1, 0) + -θA + θB - φ (0, 1)) by ring,
      show φ (0, 0) + θA + θB - φ (1, 1) = -(φ (1, 1) + -θA + -θB - φ (0, 0)) by ring,
      Real.cos_neg, Real.cos_neg,
      show φ (1, 1) + -θA + -θB - φ (0, 0) = φ (1, 1) - φ (0, 0) - θA - θB by ring,
      show φ (1, 0) + -θA + θB - φ (0, 1) = φ (1, 0) - φ (0, 1) - θA + θB by ring]
  ring

private lemma psi4Phase_chsh_exact (φ : Fin 2 × Fin 2 → ℝ) :
    let A0 := (bmvA0 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let A1 := bmvA1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let B0 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB0 φ)
    let B1 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB1 φ)
    (A0ᴴ = A0 ∧ A0 * A0 = 1 ∧ A1ᴴ = A1 ∧ A1 * A1 = 1 ∧
     B0ᴴ = B0 ∧ B0 * B0 = 1 ∧ B1ᴴ = B1 ∧ B1 * B1 = 1 ∧
     A0 * B0 = B0 * A0 ∧ A0 * B1 = B1 * A0 ∧ A1 * B0 = B0 * A1 ∧ A1 * B1 = B1 * A1) ∧
    expVal (chshOp A0 A1 B0 B1) (psi4Phase φ) =
      2 * Real.sqrt (1 + Real.sin (deltaPhi4 φ / 2) ^ 2) ∧
    (Real.sin (deltaPhi4 φ / 2) ≠ 0 → 2 < expVal (chshOp A0 A1 B0 B1) (psi4Phase φ)) ∧
    (deltaPhi4 φ = Real.pi →
      expVal (chshOp A0 A1 B0 B1) (psi4Phase φ) = 2 * Real.sqrt 2 ∧
      2 < expVal (chshOp A0 A1 B0 B1) (psi4Phase φ)) := by
  intro A0 A1 B0 B1
  set s := Real.sin (deltaPhi4 φ / 2)
  set r := Real.sqrt (1 + s ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨⟨hA0_h, hA0_sq⟩, ⟨hA1_h, hA1_sq⟩, ⟨hB0_h, hB0_sq⟩, ⟨hB1_h, hB1_sq⟩⟩ := bmvObs_herm_sq φ
  have hObs : A0ᴴ = A0 ∧ A0 * A0 = 1 ∧ A1ᴴ = A1 ∧ A1 * A1 = 1 ∧
      B0ᴴ = B0 ∧ B0 * B0 = 1 ∧ B1ᴴ = B1 ∧ B1 * B1 = 1 ∧
      A0 * B0 = B0 * A0 ∧ A0 * B1 = B1 * A0 ∧ A1 * B0 = B0 * A1 ∧ A1 * B1 = B1 * A1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_kronecker, hA0_h, Matrix.conjTranspose_one]
    · rw [← Matrix.mul_kronecker_mul, hA0_sq, Matrix.one_mul, Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, hA1_h, Matrix.conjTranspose_one]
    · rw [← Matrix.mul_kronecker_mul, hA1_sq, Matrix.one_mul, Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB0_h]
    · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hB0_sq, Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB1_h]
    · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hB1_sq, Matrix.one_kronecker_one]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  set θA := (φ (1, 0) - φ (0, 0)) - deltaPhi4 φ / 2
  set θB := (φ (0, 1) - φ (0, 0)) - deltaPhi4 φ / 2
  have hAXB : expVal (sigXY θA ⊗ₖ sigXY θB) (psi4Phase φ) = 1 := by
    rw [expVal_sigXY_sigXY,
      show φ (1, 1) - φ (0, 0) - θA - θB = 0 by dsimp only [θA, θB]; unfold deltaPhi4; ring,
      show φ (1, 0) - φ (0, 1) - θA + θB = 0 by dsimp only [θA, θB]; ring, Real.cos_zero]; norm_num
  have hAYB : expVal (sigXY θA ⊗ₖ sigXY (θB + Real.pi / 2)) (psi4Phase φ) = 0 := by
    rw [expVal_sigXY_sigXY,
      show φ (1, 1) - φ (0, 0) - θA - (θB + Real.pi / 2) = -(Real.pi / 2) by dsimp only [θA, θB]; unfold deltaPhi4; ring,
      show φ (1, 0) - φ (0, 1) - θA + (θB + Real.pi / 2) = Real.pi / 2 by dsimp only [θA, θB]; ring,
      Real.cos_neg, Real.cos_pi_div_two]; norm_num
  have hZXB : expVal (weylPauli2 0 ⊗ₖ sigXY θB) (psi4Phase φ) = 0 := by
    rw [expVal_Z_sigXY, show φ (0, 1) - φ (0, 0) - θB = deltaPhi4 φ / 2 by dsimp only [θB]; ring,
      show φ (1, 1) - φ (1, 0) - θB = -(deltaPhi4 φ / 2) by dsimp only [θB]; unfold deltaPhi4; ring,
      Real.cos_neg, sub_self]
  have hZYB : expVal (weylPauli2 0 ⊗ₖ sigXY (θB + Real.pi / 2)) (psi4Phase φ) = s := by
    rw [expVal_Z_sigXY,
      show φ (0, 1) - φ (0, 0) - (θB + Real.pi / 2) = deltaPhi4 φ / 2 - Real.pi / 2 by dsimp only [θB]; ring,
      show φ (1, 1) - φ (1, 0) - (θB + Real.pi / 2) = -(deltaPhi4 φ / 2) - Real.pi / 2 by dsimp only [θB]; unfold deltaPhi4; ring,
      show Real.cos (deltaPhi4 φ / 2 - Real.pi / 2) = Real.sin (deltaPhi4 φ / 2) by
        rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring,
      show Real.cos (-(deltaPhi4 φ / 2) - Real.pi / 2) = -Real.sin (deltaPhi4 φ / 2) by
        rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_neg]; ring]
    dsimp only [s]; ring
  have hA_mix : ∀ (c d : ℝ), expVal (sigXY θA ⊗ₖ sigMix c d θB) (psi4Phase φ) = c := fun c d => by
    have hsp : sigXY θA ⊗ₖ sigMix c d θB =
        (c : ℂ) • (sigXY θA ⊗ₖ sigXY θB) + (d : ℂ) • (sigXY θA ⊗ₖ sigXY (θB + Real.pi / 2)) := by
      unfold sigMix; rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul]
    rw [hsp, expVal_add, expVal_smul_real, expVal_smul_real, hAXB, hAYB]; ring
  have hZ_mix : ∀ (c d : ℝ), expVal (weylPauli2 0 ⊗ₖ sigMix c d θB) (psi4Phase φ) = d * s := fun c d => by
    have hsp : weylPauli2 0 ⊗ₖ sigMix c d θB =
        (c : ℂ) • (weylPauli2 0 ⊗ₖ sigXY θB) + (d : ℂ) • (weylPauli2 0 ⊗ₖ sigXY (θB + Real.pi / 2)) := by
      unfold sigMix; rw [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul]
    rw [hsp, expVal_add, expVal_smul_real, expVal_smul_real, hZXB, hZYB]; ring
  have hCHSH : expVal (chshOp A0 A1 B0 B1) (psi4Phase φ) = 2 * r := by
    dsimp only [chshOp, A0, A1, B0, B1, bmvA0, bmvA1, bmvB0, bmvB1]
    rw [expVal_sub, expVal_add, expVal_add]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hA_mix (1 / r) (s / r), hA_mix (1 / r) (-(s / r)), hZ_mix (1 / r) (s / r), hZ_mix (1 / r) (-(s / r))]
    have hsq_sum : 2 + 2 * s ^ 2 = 2 * r ^ 2 := by linarith [hr_sq]
    field_simp [hr_pos.ne']; linarith [hsq_sum]
  have hgt2 : Real.sin (deltaPhi4 φ / 2) ≠ 0 → 2 < expVal (chshOp A0 A1 B0 B1) (psi4Phase φ) := by
    intro hs_ne; rw [hCHSH]
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
    have hrt : 1 < r := by
      dsimp only [r]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + s ^ 2) := Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 hs2)
    linarith
  have hpi : deltaPhi4 φ = Real.pi →
      expVal (chshOp A0 A1 B0 B1) (psi4Phase φ) = 2 * Real.sqrt 2 ∧
      2 < expVal (chshOp A0 A1 B0 B1) (psi4Phase φ) := by
    intro hdpi
    have hs1 : s = 1 := by dsimp only [s]; rw [hdpi, Real.sin_pi_div_two]
    refine ⟨by rw [hCHSH]; dsimp only [r]; rw [hs1]; norm_num, hgt2 (by rw [hdpi, Real.sin_pi_div_two]; norm_num)⟩
  exact ⟨hObs, hCHSH, hgt2, hpi⟩

private lemma psi4Phase_chsh_at_pi (φ : Fin 2 × Fin 2 → ℝ) (hpi : deltaPhi4 φ = Real.pi) :
    expVal (chshOp ((bmvA0 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (bmvA1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB0 φ))
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB1 φ))) (psi4Phase φ) = 2 * Real.sqrt 2 ∧
    2 < expVal (chshOp ((bmvA0 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (bmvA1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB0 φ))
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB1 φ))) (psi4Phase φ) :=
  (psi4Phase_chsh_exact φ).2.2.2 hpi


/-! ## §2 Continuum BMV Gravitational Entanglement (`Phi_N`), Reduced Purity `(3 + cos Δφ) / 4`, & Bell-CHSH `2√2` -/

/-- Branch-pair spatial separation `d_ab` (`d_LL = d_RR = D`, `d_LR = D + d`, `d_RL = D - d`). -/
def bmvBranchDist (D d : ℝ) (p : Fin 2 × Fin 2) : ℝ :=
  if p.1 = 0 then (if p.2 = 0 then D else D + d) else (if p.2 = 0 then D - d else D)

/-- Gravitational phase `φ_ab = -τ * m_A * Phi_N G m_B d_ab` (`NewtonAndRedshift.Phi_N`). -/
noncomputable def bmvGravPhase (G m_A m_B τ D d : ℝ) (p : Fin 2 × Fin 2) : ℝ :=
  -τ * m_A * Phi_N G m_B (bmvBranchDist D d p)

/-- Unitary 4-branch diagonal gravitational phase operator `U_grav_BMV` on `Fin 2 × Fin 2`. -/
noncomputable def U_grav_BMV (G m_A m_B τ D d : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagPhaseOp (bmvGravPhase G m_A m_B τ D d)

/-- Gravitationally entangled two-body BMV state `U_grav_BMV *ᵥ psiPlusPair`. -/
noncomputable def psi_BMV (G m_A m_B τ D d : ℝ) : Fin 2 × Fin 2 → ℂ :=
  U_grav_BMV G m_A m_B τ D d *ᵥ psiPlusPair

/-- Interaction time `τ_π = π D (D^2 - d^2) / (2 G m_A m_B d^2)` yielding `Δφ = π`. -/
noncomputable def tau_BMV_pi (G m_A m_B D d : ℝ) : ℝ :=
  Real.pi * D * (D ^ 2 - d ^ 2) / (2 * G * m_A * m_B * d ^ 2)

private lemma bmvGravPhase_vals (G m_A m_B τ D d : ℝ) :
    bmvGravPhase G m_A m_B τ D d (0, 0) = G * m_A * m_B * τ / D ∧
    bmvGravPhase G m_A m_B τ D d (0, 1) = G * m_A * m_B * τ / (D + d) ∧
    bmvGravPhase G m_A m_B τ D d (1, 0) = G * m_A * m_B * τ / (D - d) ∧
    bmvGravPhase G m_A m_B τ D d (1, 1) = G * m_A * m_B * τ / D := by
  unfold bmvGravPhase bmvBranchDist Phi_N
  refine ⟨by simp only [↓reduceIte]; ring,
    by simp only [↓reduceIte, fin2_one_ne_zero]; ring,
    by simp only [↓reduceIte, fin2_one_ne_zero]; ring,
    by simp only [↓reduceIte, fin2_one_ne_zero]; ring⟩

private lemma bmv_deltaPhi_eq (G m_A m_B τ D d : ℝ) (hd : 0 < d) (hdD : d < D) :
    deltaPhi4 (bmvGravPhase G m_A m_B τ D d) =
      G * m_A * m_B * τ * (2 * d ^ 2 / (D * (D ^ 2 - d ^ 2))) := by
  obtain ⟨h00, h01, h10, h11⟩ := bmvGravPhase_vals G m_A m_B τ D d
  unfold deltaPhi4; rw [h00, h01, h10, h11]
  have hD : D ≠ 0 := by linarith
  have hDp : D + d ≠ 0 := by linarith
  have hDm : D - d ≠ 0 := by linarith
  have hD2 : D ^ 2 - d ^ 2 ≠ 0 := by nlinarith
  field_simp [hD, hDp, hDm, hD2]; ring

private lemma bmv_deltaPhi_pos (G m_A m_B τ D d : ℝ)
    (hG : 0 < G) (hmA : 0 < m_A) (hmB : 0 < m_B) (hτ : 0 < τ) (hd : 0 < d) (hdD : d < D) :
    0 < deltaPhi4 (bmvGravPhase G m_A m_B τ D d) := by
  rw [bmv_deltaPhi_eq G m_A m_B τ D d hd hdD]
  have hD : 0 < D := lt_trans hd hdD
  have hD2 : 0 < D ^ 2 - d ^ 2 := by nlinarith
  positivity

private lemma bmv_deltaPhi_pi (G m_A m_B D d : ℝ)
    (hG : 0 < G) (hmA : 0 < m_A) (hmB : 0 < m_B) (hd : 0 < d) (hdD : d < D) :
    0 < tau_BMV_pi G m_A m_B D d ∧
    deltaPhi4 (bmvGravPhase G m_A m_B (tau_BMV_pi G m_A m_B D d) D d) = Real.pi := by
  have hD : 0 < D := lt_trans hd hdD
  have hD2 : 0 < D ^ 2 - d ^ 2 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by unfold tau_BMV_pi; positivity, ?_⟩
  rw [bmv_deltaPhi_eq G m_A m_B (tau_BMV_pi G m_A m_B D d) D d hd hdD]
  unfold tau_BMV_pi
  field_simp [hG.ne', hmA.ne', hmB.ne', hd.ne', hD.ne', hD2.ne']

/-- **Theorem 1 (`BMV_GravitationalPhase_ReducedDensityPurity_And_CHSHViolation`, `CRY-099` / `QUA-042`):**
Continuum Newtonian two-body BMV entanglement from `NewtonAndRedshift.Phi_N`:
unitarity (`Uᴴ * U = 1`, `cNormSq = 1`), nonzero entangling phase `Δφ = G m_A m_B τ (2 d^2 / (D (D^2 - d^2)))`,
exact `2 × 2` reduced density purity `Tr(ρ_A^2) = (3 + cos Δφ) / 4`, exact non-separability iff `cexp(i Δφ) ≠ 1`,
and `weylPauli2` Bell-CHSH violation `2 √(1 + sin^2(Δφ/2)) > 2` (`2 √2 > 2` at `Δφ = π`) vs `Part3`'s LHV `≤ 2`. -/
theorem BMV_GravitationalPhase_ReducedDensityPurity_And_CHSHViolation :
    (∀ (G m_A m_B τ D d : ℝ),
      0 < G → 0 < m_A → 0 < m_B → 0 < τ → 0 < d → d < D →
      let U := U_grav_BMV G m_A m_B τ D d
      let φ := bmvGravPhase G m_A m_B τ D d
      let ψ := psi_BMV G m_A m_B τ D d
      let Δφ := deltaPhi4 φ
      let ρ_A := partialTraceB (rhoPure ψ)
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ χ : Fin 2 × Fin 2 → ℂ, cNormSq (U *ᵥ χ) = cNormSq χ) ∧
      cNormSq ψ = 1 ∧
      (φ (0, 0) = G * m_A * m_B * τ / D ∧
       φ (0, 1) = G * m_A * m_B * τ / (D + d) ∧
       φ (1, 0) = G * m_A * m_B * τ / (D - d) ∧
       φ (1, 1) = G * m_A * m_B * τ / D) ∧
      Δφ = G * m_A * m_B * τ * (2 * d ^ 2 / (D * (D ^ 2 - d ^ 2))) ∧
      0 < Δφ ∧
      ρ_Aᴴ = ρ_A ∧
      Matrix.trace ρ_A = 1 ∧
      Matrix.trace (ρ_A * ρ_A) = (((3 + Real.cos Δφ) / 4 : ℝ) : ℂ) ∧
      (Matrix.trace (ρ_A * ρ_A)).re = (3 + Real.cos Δφ) / 4 ∧
      ((Matrix.trace (ρ_A * ρ_A)).re = 1 ↔ Real.cos Δφ = 1) ∧
      ((Matrix.trace (ρ_A * ρ_A)).re < 1 ↔ Real.cos Δφ < 1) ∧
      ((∃ u v : Fin 2 → ℂ, ψ = vecKron u v) ↔ Complex.exp ((Δφ : ℂ) * Complex.I) = 1) ∧
      (Δφ < 2 * Real.pi →
        (Matrix.trace (ρ_A * ρ_A)).re < 1 ∧
        ¬ (∃ u v : Fin 2 → ℂ, ψ = vecKron u v) ∧
        let A0 := (bmvA0 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        let A1 := bmvA1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        let B0 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB0 φ)
        let B1 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB1 φ)
        expVal (chshOp A0 A1 B0 B1) ψ = 2 * Real.sqrt (1 + Real.sin (Δφ / 2) ^ 2) ∧
        2 < expVal (chshOp A0 A1 B0 B1) ψ)) ∧
    (∀ (G m_A m_B D d : ℝ),
      0 < G → 0 < m_A → 0 < m_B → 0 < d → d < D →
      let τ := tau_BMV_pi G m_A m_B D d
      let φ := bmvGravPhase G m_A m_B τ D d
      let ψ := psi_BMV G m_A m_B τ D d
      let ρ_A := partialTraceB (rhoPure ψ)
      let A0 := (bmvA0 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      let A1 := bmvA1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      let B0 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB0 φ)
      let B1 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB1 φ)
      0 < τ ∧
      deltaPhi4 φ = Real.pi ∧
      ρ_A = (1 / 2 : ℂ) • 1 ∧
      (Matrix.trace (ρ_A * ρ_A)).re = (1 / 2 : ℝ) ∧
      (Matrix.trace (ρ_A * ρ_A)).re < 1 ∧
      ¬ (∃ u v : Fin 2 → ℂ, ψ = vecKron u v) ∧
      (A0ᴴ = A0 ∧ A0 * A0 = 1 ∧ A1ᴴ = A1 ∧ A1 * A1 = 1 ∧
       B0ᴴ = B0 ∧ B0 * B0 = 1 ∧ B1ᴴ = B1 ∧ B1 * B1 = 1 ∧
       A0 * B0 = B0 * A0 ∧ A0 * B1 = B1 * A0 ∧ A1 * B0 = B0 * A1 ∧ A1 * B1 = B1 * A1) ∧
      expVal (chshOp A0 A1 B0 B1) ψ = 2 * Real.sqrt 2 ∧
      |expVal (chshOp A0 A1 B0 B1) ψ| = 2 * Real.sqrt 2 ∧
      2 < expVal (chshOp A0 A1 B0 B1) ψ ∧
      (∀ {Λ : Type} [Fintype Λ] (p a0 a1 b0 b1 : Λ → ℝ),
        (∀ l, 0 ≤ p l) → ∑ l, p l = 1 →
        (∀ l, |a0 l| ≤ 1) → (∀ l, |a1 l| ≤ 1) → (∀ l, |b0 l| ≤ 1) → (∀ l, |b1 l| ≤ 1) →
        |lhvCorr p a0 b0 + lhvCorr p a0 b1 + lhvCorr p a1 b0 - lhvCorr p a1 b1| ≤ 2 ∧
        |lhvCorr p a0 b0 + lhvCorr p a0 b1 + lhvCorr p a1 b0 - lhvCorr p a1 b1| <
          expVal (chshOp A0 A1 B0 B1) ψ)) := by
  refine ⟨?_, ?_⟩
  · intro G m_A m_B τ D d hG hmA hmB hτ hd hdD U φ ψ Δφ ρ_A
    obtain ⟨hU1, hU2⟩ := diagPhaseOp_unitary φ
    have hred := psi4Phase_reduced_props φ
    have hsep := psi4Phase_separable_iff φ
    have hchsh := psi4Phase_chsh_exact φ
    have hdphi_pos := bmv_deltaPhi_pos G m_A m_B τ D d hG hmA hmB hτ hd hdD
    refine ⟨hU1, hU2, fun χ => diagPhaseOp_normSq φ χ, psi4Phase_normSq φ,
      bmvGravPhase_vals G m_A m_B τ D d, bmv_deltaPhi_eq G m_A m_B τ D d hd hdD, hdphi_pos,
      hred.1, hred.2.1, hred.2.2.2.2.1, hred.2.2.2.2.2.1, hred.2.2.2.2.2.2.1,
      hred.2.2.2.2.2.2.2.1, hsep, fun hlt2pi => ?_⟩
    obtain ⟨hcos_lt, hsin_pos, hexp_ne⟩ := cos_lt_one_and_sin_half_pos_of_Ioo hdphi_pos hlt2pi
    exact ⟨hred.2.2.2.2.2.2.2.1.mpr hcos_lt, mt hsep.mp hexp_ne, hchsh.2.1, hchsh.2.2.1 hsin_pos.ne'⟩
  · intro G m_A m_B D d hG hmA hmB hd hdD τ φ ψ ρ_A A0 A1 B0 B1
    obtain ⟨htau_pos, hdpi⟩ := bmv_deltaPhi_pi G m_A m_B D d hG hmA hmB hd hdD
    have hred := psi4Phase_reduced_props φ
    have hsep := psi4Phase_separable_iff φ
    have hchsh := psi4Phase_chsh_exact φ
    have hexp_pi : Complex.exp ((deltaPhi4 φ : ℂ) * Complex.I) = -1 := by
      rw [hdpi, Complex.exp_pi_mul_I]
    obtain ⟨hrho_half, hpurity_half⟩ := hred.2.2.2.2.2.2.2.2 hexp_pi
    obtain ⟨hval, hgt2⟩ := hchsh.2.2.2 hdpi
    have hnonsep : ¬ (∃ u v : Fin 2 → ℂ, ψ = vecKron u v) := fun h => by
      have h1 := hsep.mp h; rw [hexp_pi] at h1; norm_num at h1
    have hpur_lt : (Matrix.trace (ρ_A * ρ_A)).re < 1 := by
      dsimp only [ρ_A, ψ]
      change (Matrix.trace (partialTraceB (rhoPure (psi4Phase φ)) *
        partialTraceB (rhoPure (psi4Phase φ)))).re < 1
      rw [hpurity_half]; norm_num
    have habs_val : |expVal (chshOp A0 A1 B0 B1) ψ| = 2 * Real.sqrt 2 := by
      dsimp only [A0, A1, B0, B1, ψ]
      change |expVal (chshOp ((bmvA0 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (bmvA1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB0 φ))
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB1 φ))) (psi4Phase φ)| = 2 * Real.sqrt 2
      rw [hval, abs_of_pos (by positivity)]
    refine ⟨htau_pos, hdpi, hrho_half, hpurity_half, hpur_lt, hnonsep, hchsh.1,
      hval, habs_val, hgt2, fun {Λ} _ p a0 a1 b0 b1 hp hs ha0 ha1 hb0 hb1 => ?_⟩
    have hb := CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.1 p a0 a1 b0 b1 hp hs ha0 ha1 hb0 hb1
    exact ⟨hb, lt_of_le_of_lt hb hgt2⟩


/-! ## §3 `FCC12` Discrete Poisson Gravity (`Phi_FCC`) + `U_SG_split` Two-Body Entanglement (`CRY-099`) -/

/-- Lower Stern-Gerlach spatial branch of Body A on `FCC12`: `fccShiftVec 3 = (1, 0, 11)`. -/
def xL_SG : FCC12 := fccShiftVec 3

/-- Upper Stern-Gerlach spatial branch of Body A on `FCC12`: `fccShiftVec 2 = (1, 0, 1)`. -/
def xR_SG : FCC12 := fccShiftVec 2

/-- Center offset `2 • (fccShiftVec 2 - fccShiftVec 3) = (0, 0, 4)` separating Body B from Body A on `FCC12`. -/
def y0_SG : FCC12 := 2 • (fccShiftVec 2 - fccShiftVec 3)

/-- Lower Stern-Gerlach spatial branch of Body B on `FCC12`: `y0_SG + fccShiftVec 3 = (1, 0, 3)`. -/
def yL_SG : FCC12 := y0_SG + fccShiftVec 3

/-- Upper Stern-Gerlach spatial branch of Body B on `FCC12`: `y0_SG + fccShiftVec 2 = (1, 0, 5)`. -/
def yR_SG : FCC12 := y0_SG + fccShiftVec 2

private lemma fcc_sg_distinct :
    xL_SG ≠ xR_SG ∧ yL_SG ≠ yR_SG ∧
    xL_SG ≠ yL_SG ∧ xL_SG ≠ yR_SG ∧ xR_SG ≠ yL_SG ∧ xR_SG ≠ yR_SG :=
  ⟨fun h => absurd (congrArg Subtype.val h) (by decide),
   fun h => absurd (congrArg Subtype.val h) (by decide),
   fun h => absurd (congrArg Subtype.val h) (by decide),
   fun h => absurd (congrArg Subtype.val h) (by decide),
   fun h => absurd (congrArg Subtype.val h) (by decide),
   fun h => absurd (congrArg Subtype.val h) (by decide)⟩

private lemma fcc_sg_diffs_nat :
    ((xL_SG - yR_SG).1 0).val = 0 ∧ ((xL_SG - yR_SG).1 1).val = 0 ∧ ((xL_SG - yR_SG).1 2).val = 6 ∧
    ((xR_SG - yL_SG).1 0).val = 0 ∧ ((xR_SG - yL_SG).1 1).val = 0 ∧ ((xR_SG - yL_SG).1 2).val = 10 ∧
    ((xL_SG - yL_SG).1 0).val = 0 ∧ ((xL_SG - yL_SG).1 1).val = 0 ∧ ((xL_SG - yL_SG).1 2).val = 8 ∧
    ((xR_SG - yR_SG).1 0).val = 0 ∧ ((xR_SG - yR_SG).1 1).val = 0 ∧ ((xR_SG - yR_SG).1 2).val = 8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma green0Nat_0_0_6 : green0Nat 0 0 6 = (-410951407761079 : ℤ) := by decide
private lemma green0Nat_0_0_10 : green0Nat 0 0 10 = (10247232529180265 : ℤ) := by decide
private lemma green0Nat_0_0_8 : green0Nat 0 0 8 = (1358382504269201 : ℤ) := by decide

/-- Exact discrete `FCC12` Green's function entangling difference
`G_0(x_L - y_R) + G_0(x_R - y_L) - G_0(x_L - y_L) - G_0(x_R - y_R)`. -/
noncomputable def deltaG_FCC : ℝ :=
  green0FCC (xL_SG - yR_SG) + green0FCC (xR_SG - yL_SG) -
    green0FCC (xL_SG - yL_SG) - green0FCC (xR_SG - yR_SG)

/-- Exact rational value of `deltaG_FCC = 148323252351683 / 1794693103683480 > 0`. -/
lemma deltaG_FCC_eq :
    deltaG_FCC = (148323252351683 : ℝ) / (1794693103683480 : ℝ) := by
  have hd := fcc_sg_diffs_nat
  unfold deltaG_FCC green0FCC greenDenom
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2,
      green0Nat_0_0_6, green0Nat_0_0_10, green0Nat_0_0_8]
  norm_num

private lemma deltaG_FCC_pos : 0 < deltaG_FCC := by rw [deltaG_FCC_eq]; norm_num

/-- Two-body gravitational phase on `FCC12 × FCC12` from `NewtonAndRedshift.Phi_FCC`. -/
noncomputable def phiFCC_pair (G m_A m_B τ : ℝ) (p : FCC12 × FCC12) : ℝ :=
  -τ * m_A * Phi_FCC G m_B (p.1 - p.2)

/-- Induced `2 × 2` branch phase matrix on `Fin 2 × Fin 2` for `(xL_SG, xR_SG) × (yL_SG, yR_SG)`. -/
noncomputable def phiFCC_branch (G m_A m_B τ : ℝ) (p : Fin 2 × Fin 2) : ℝ :=
  phiFCC_pair G m_A m_B τ (if p.1 = 0 then xL_SG else xR_SG, if p.2 = 0 then yL_SG else yR_SG)

/-- Full `864^2 × 864^2` diagonal gravitational phase unitary `U_grav_FCC` on `FCC12 × FCC12`. -/
noncomputable def U_grav_FCC (G m_A m_B τ : ℝ) : Matrix (FCC12 × FCC12) (FCC12 × FCC12) ℂ :=
  diagPhaseOp (phiFCC_pair G m_A m_B τ)

/-- Exact `FCC12` interaction time `τ_π = π / (G * m_A * m_B * |ΔG_FCC|)` yielding `Δφ_FCC = π`. -/
noncomputable def tau_FCC_pi (G m_A m_B : ℝ) : ℝ :=
  Real.pi / (G * m_A * m_B * |deltaG_FCC|)

/-- Site-`y0` localized initial spinor `δ_{y0} ⊗ (α |0⟩ + β |1⟩)` on `FCC12 × Fin 2`. -/
def psiSG_at (y0 : FCC12) (α β : ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  if x = y0 then (if s = 0 then α else β) else 0

/-- Local unitary spin-recombination CNOT swapping spin `0 ↔ 1` at `x_flip` on `FCC12 × Fin 2`. -/
def U_spin_recombine (x_flip : FCC12) (Ψ : FCC12 → Fin 2 → ℂ) (x : FCC12) (s : Fin 2) : ℂ :=
  if x = x_flip then (if s = 0 then Ψ x 1 else Ψ x 0) else Ψ x s

/-- Embed a `2 × 2`-branch state `ψ : Fin 2 × Fin 2 → ℂ` onto `{x0, x1} × {y0, y1} ⊆ FCC12 × FCC12`. -/
def embedPair2 (x0 x1 y0 y1 : FCC12) (ψ : Fin 2 × Fin 2 → ℂ) : FCC12 × FCC12 → ℂ :=
  fun p =>
    if p.1 = x0 then (if p.2 = y0 then ψ (0, 0) else if p.2 = y1 then ψ (0, 1) else 0)
    else if p.1 = x1 then (if p.2 = y0 then ψ (1, 0) else if p.2 = y1 then ψ (1, 1) else 0)
    else 0

/-- Embed a `2 × 2` qubit operator `M` onto `{p0, p1} ⊆ FCC12` (identity on orthogonal complement). -/
def embedFCC2 (p0 p1 : FCC12) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix FCC12 FCC12 ℂ :=
  Matrix.of fun x y =>
    if x = p0 then (if y = p0 then M 0 0 else if y = p1 then M 0 1 else 0)
    else if x = p1 then (if y = p0 then M 1 0 else if y = p1 then M 1 1 else 0)
    else if x = y then 1 else 0

/-- Prepared coherent `FCC12` Body A spatial superposition from `U_SG_split (psiSG_origin ...)`. -/
noncomputable def psiFCC_SG_A : FCC12 → Fin 2 → ℂ :=
  U_spin_recombine xL_SG
    (U_SG_split (psiSG_origin ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ)))

/-- Prepared coherent `FCC12` Body B spatial superposition from `U_SG_split (psiSG_at y0_SG ...)`. -/
noncomputable def psiFCC_SG_B : FCC12 → Fin 2 → ℂ :=
  U_spin_recombine yL_SG
    (U_SG_split (psiSG_at y0_SG ((1 / Real.sqrt 2 : ℝ) : ℂ) ((1 / Real.sqrt 2 : ℝ) : ℂ)))

/-- Initial `FCC12 × FCC12` two-body spatial product state from `psiFCC_SG_A` and `psiFCC_SG_B`. -/
noncomputable def psiFCC_init : FCC12 × FCC12 → ℂ :=
  fun p => psiFCC_SG_A p.1 0 * psiFCC_SG_B p.2 0

/-- Gravitationally entangled `FCC12 × FCC12` two-body state `U_grav_FCC G m_A m_B τ *ᵥ psiFCC_init`. -/
noncomputable def psiFCC_ent (G m_A m_B τ : ℝ) : FCC12 × FCC12 → ℂ :=
  U_grav_FCC G m_A m_B τ *ᵥ psiFCC_init

private lemma fcc_sum_collapse2 {M : Type*} [AddCommMonoid M]
    (p0 p1 : FCC12) (hp : p0 ≠ p1) (f : FCC12 → M)
    (hz : ∀ z : FCC12, z ≠ p0 → z ≠ p1 → f z = 0) :
    ∑ z : FCC12, f z = f p0 + f p1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p0),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨Ne.symm hp, Finset.mem_univ p1⟩)]
  have h0 : ∑ z ∈ (Finset.univ.erase p0).erase p1, f z = 0 := Finset.sum_eq_zero fun z hmem =>
    hz z (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 (Finset.mem_erase.mp hmem).1
  rw [h0, add_zero]

private lemma embedPair2_eq_zero_of_ne (x0 x1 y0 y1 : FCC12) (ψ : Fin 2 × Fin 2 → ℂ)
    {x y : FCC12} (h : (x ≠ x0 ∧ x ≠ x1) ∨ (y ≠ y0 ∧ y ≠ y1)) :
    embedPair2 x0 x1 y0 y1 ψ (x, y) = 0 := by
  unfold embedPair2
  rcases h with ⟨hx0, hx1⟩ | ⟨hy0, hy1⟩
  · rw [if_neg hx0, if_neg hx1]
  · by_cases hx0 : x = x0
    · rw [if_pos hx0, if_neg hy0, if_neg hy1]
    · by_cases hx1 : x = x1
      · rw [if_neg hx0, if_pos hx1, if_neg hy0, if_neg hy1]
      · rw [if_neg hx0, if_neg hx1]

private lemma embedPair2_00 (x0 x1 y0 y1 : FCC12) (ψ : Fin 2 × Fin 2 → ℂ) :
    embedPair2 x0 x1 y0 y1 ψ (x0, y0) = ψ (0, 0) := by
  unfold embedPair2; rw [if_pos rfl, if_pos rfl]

private lemma embedPair2_01 (x0 x1 y0 y1 : FCC12) (hy : y0 ≠ y1) (ψ : Fin 2 × Fin 2 → ℂ) :
    embedPair2 x0 x1 y0 y1 ψ (x0, y1) = ψ (0, 1) := by
  unfold embedPair2; rw [if_pos rfl, if_neg hy.symm, if_pos rfl]

private lemma embedPair2_10 (x0 x1 y0 y1 : FCC12) (hx : x0 ≠ x1) (ψ : Fin 2 × Fin 2 → ℂ) :
    embedPair2 x0 x1 y0 y1 ψ (x1, y0) = ψ (1, 0) := by
  unfold embedPair2; rw [if_neg hx.symm, if_pos rfl, if_pos rfl]

private lemma embedPair2_11 (x0 x1 y0 y1 : FCC12) (hx : x0 ≠ x1) (hy : y0 ≠ y1)
    (ψ : Fin 2 × Fin 2 → ℂ) :
    embedPair2 x0 x1 y0 y1 ψ (x1, y1) = ψ (1, 1) := by
  unfold embedPair2; rw [if_neg hx.symm, if_pos rfl, if_neg hy.symm, if_pos rfl]

private lemma embedFCC2_00 (p0 p1 : FCC12) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embedFCC2 p0 p1 M p0 p0 = M 0 0 := by
  unfold embedFCC2; rw [Matrix.of_apply, if_pos rfl, if_pos rfl]

private lemma embedFCC2_01 (p0 p1 : FCC12) (hp : p0 ≠ p1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embedFCC2 p0 p1 M p0 p1 = M 0 1 := by
  unfold embedFCC2; rw [Matrix.of_apply, if_pos rfl, if_neg hp.symm, if_pos rfl]

private lemma embedFCC2_10 (p0 p1 : FCC12) (hp : p0 ≠ p1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embedFCC2 p0 p1 M p1 p0 = M 1 0 := by
  unfold embedFCC2; rw [Matrix.of_apply, if_neg hp.symm, if_pos rfl, if_pos rfl]

private lemma embedFCC2_11 (p0 p1 : FCC12) (hp : p0 ≠ p1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embedFCC2 p0 p1 M p1 p1 = M 1 1 := by
  unfold embedFCC2; rw [Matrix.of_apply, if_neg hp.symm, if_pos rfl, if_neg hp.symm, if_pos rfl]

private lemma embedFCC2_row0_off (p0 p1 y : FCC12) (hy0 : y ≠ p0) (hy1 : y ≠ p1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : embedFCC2 p0 p1 M p0 y = 0 := by
  unfold embedFCC2; rw [Matrix.of_apply, if_pos rfl, if_neg hy0, if_neg hy1]

private lemma embedFCC2_row1_off (p0 p1 y : FCC12) (hp : p0 ≠ p1) (hy0 : y ≠ p0) (hy1 : y ≠ p1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : embedFCC2 p0 p1 M p1 y = 0 := by
  unfold embedFCC2; rw [Matrix.of_apply, if_neg hp.symm, if_pos rfl, if_neg hy0, if_neg hy1]

private lemma embedFCC2_off (p0 p1 x y : FCC12) (hx0 : x ≠ p0) (hx1 : x ≠ p1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embedFCC2 p0 p1 M x y = (if x = y then 1 else 0) := by
  unfold embedFCC2; rw [Matrix.of_apply, if_neg hx0, if_neg hx1]

private lemma U_SG_split_unitary (Ψ : FCC12 → Fin 2 → ℂ) :
    normSq2 (U_SG_split Ψ) = normSq2 Ψ := by
  unfold normSq2 U_SG_split
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x s => ‖Ψ x s‖ ^ 2), Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [eq_self_iff_true, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
  have h0 : (∑ x : FCC12, ‖Ψ (x - fccShiftVec 2) 0‖ ^ 2) = ∑ x : FCC12, ‖Ψ x 0‖ ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (fccShiftVec 2)) (fun y => ‖Ψ y 0‖ ^ 2)
  have h1 : (∑ x : FCC12, ‖Ψ (x - fccShiftVec 3) 1‖ ^ 2) = ∑ x : FCC12, ‖Ψ x 1‖ ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (fccShiftVec 3)) (fun y => ‖Ψ y 1‖ ^ 2)
  rw [h0, h1]

private lemma U_spin_recombine_unitary (x_flip : FCC12) (Ψ : FCC12 → Fin 2 → ℂ) :
    normSq2 (U_spin_recombine x_flip Ψ) = normSq2 Ψ := by
  unfold normSq2 U_spin_recombine
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  by_cases hx : x = x_flip
  · rw [if_pos hx, if_pos hx, if_pos rfl, if_neg fin2_one_ne_zero]; ring
  · rw [if_neg hx, if_neg hx]

private lemma psiSG_at_normSq2 (y0 : FCC12) (α β : ℂ) :
    normSq2 (psiSG_at y0 α β) = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  unfold normSq2 psiSG_at
  rw [Finset.sum_eq_single y0]
  · rw [Fin.sum_univ_two, if_pos rfl, if_pos rfl, if_pos rfl, if_neg fin2_one_ne_zero]
  · intro x _ hx; rw [Fin.sum_univ_two, if_neg hx, if_neg hx, norm_zero]; ring
  · intro h; exact absurd (Finset.mem_univ y0) h

private lemma psiFCC_SG_prep :
    normSq2 psiFCC_SG_A = 1 ∧ normSq2 psiFCC_SG_B = 1 ∧
    (∀ x : FCC12, psiFCC_SG_A x 0 =
      (if x = xL_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ)
       else if x = xR_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) ∧ psiFCC_SG_A x 1 = 0) ∧
    (∀ y : FCC12, psiFCC_SG_B y 0 =
      (if y = yL_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ)
       else if y = yR_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) ∧ psiFCC_SG_B y 1 = 0) ∧
    psiFCC_init = embedPair2 xL_SG xR_SG yL_SG yR_SG psiPlusPair := by
  have hx_ne : xL_SG ≠ xR_SG := fcc_sg_distinct.1
  have hy_ne : yL_SG ≠ yR_SG := fcc_sg_distinct.2.1
  have hnorm_half : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 + ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnA : normSq2 psiFCC_SG_A = 1 := by
    unfold psiFCC_SG_A; rw [U_spin_recombine_unitary, U_SG_split_unitary]
    change normSq2 (psiSG_at 0 _ _) = 1; rw [psiSG_at_normSq2, hnorm_half]
  have hnB : normSq2 psiFCC_SG_B = 1 := by
    unfold psiFCC_SG_B; rw [U_spin_recombine_unitary, U_SG_split_unitary, psiSG_at_normSq2, hnorm_half]
  have hA_eval : ∀ x : FCC12, psiFCC_SG_A x 0 =
      (if x = xL_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ)
       else if x = xR_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) ∧ psiFCC_SG_A x 1 = 0 := by
    intro x; unfold psiFCC_SG_A U_spin_recombine U_SG_split psiSG_origin
    have hs2 : x - fccShiftVec 2 = 0 ↔ x = xR_SG := by rw [sub_eq_zero]; rfl
    have hs3 : x - fccShiftVec 3 = 0 ↔ x = xL_SG := by rw [sub_eq_zero]; rfl
    refine ⟨?_, ?_⟩
    · by_cases hxL : x = xL_SG
      · rw [if_pos hxL, if_pos rfl, if_neg fin2_one_ne_zero, if_pos (hs3.mpr hxL),
            if_neg fin2_one_ne_zero, if_pos hxL]
      · by_cases hxR : x = xR_SG
        · rw [if_neg hxL, if_pos rfl, if_pos (hs2.mpr hxR), if_pos rfl, if_neg hxL, if_pos hxR]
        · rw [if_neg hxL, if_pos rfl, if_neg (mt hs2.mp hxR), if_neg hxL, if_neg hxR]
    · by_cases hxL : x = xL_SG
      · have hneR : x ≠ xR_SG := hxL ▸ hx_ne
        rw [if_pos hxL, if_neg fin2_one_ne_zero, if_pos rfl, if_neg (mt hs2.mp hneR)]
      · rw [if_neg hxL, if_neg fin2_one_ne_zero, if_neg (mt hs3.mp hxL)]
  have hB_eval : ∀ y : FCC12, psiFCC_SG_B y 0 =
      (if y = yL_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ)
       else if y = yR_SG then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) ∧ psiFCC_SG_B y 1 = 0 := by
    intro y; unfold psiFCC_SG_B U_spin_recombine U_SG_split psiSG_at
    have hs2 : y - fccShiftVec 2 = y0_SG ↔ y = yR_SG := by rw [sub_eq_iff_eq_add]; rfl
    have hs3 : y - fccShiftVec 3 = y0_SG ↔ y = yL_SG := by rw [sub_eq_iff_eq_add]; rfl
    refine ⟨?_, ?_⟩
    · by_cases hyL : y = yL_SG
      · rw [if_pos hyL, if_pos rfl, if_neg fin2_one_ne_zero, if_pos (hs3.mpr hyL),
            if_neg fin2_one_ne_zero, if_pos hyL]
      · by_cases hyR : y = yR_SG
        · rw [if_neg hyL, if_pos rfl, if_pos (hs2.mpr hyR), if_pos rfl, if_neg hyL, if_pos hyR]
        · rw [if_neg hyL, if_pos rfl, if_neg (mt hs2.mp hyR), if_neg hyL, if_neg hyR]
    · by_cases hyL : y = yL_SG
      · have hneR : y ≠ yR_SG := hyL ▸ hy_ne
        rw [if_pos hyL, if_neg fin2_one_ne_zero, if_pos rfl, if_neg (mt hs2.mp hneR)]
      · rw [if_neg hyL, if_neg fin2_one_ne_zero, if_neg (mt hs3.mp hyL)]
  have hinit : psiFCC_init = embedPair2 xL_SG xR_SG yL_SG yR_SG psiPlusPair := by
    ext p; rcases p with ⟨x, y⟩; unfold psiFCC_init
    rw [(hA_eval x).1, (hB_eval y).1]
    have hp_val : ∀ a b : Fin 2,
        psiPlusPair (a, b) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
      fun _ _ => rfl
    by_cases hxL : x = xL_SG
    · by_cases hyL : y = yL_SG
      · rw [hxL, hyL, if_pos rfl, if_pos rfl, embedPair2_00, hp_val]
      · by_cases hyR : y = yR_SG
        · rw [hxL, hyR, if_pos rfl, if_neg hy_ne.symm, if_pos rfl,
              embedPair2_01 _ _ _ _ hy_ne, hp_val]
        · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inr ⟨hyL, hyR⟩), if_neg hyL, if_neg hyR,
              mul_zero]
    · by_cases hxR : x = xR_SG
      · by_cases hyL : y = yL_SG
        · rw [hxR, hyL, if_neg hx_ne.symm, if_pos rfl, if_pos rfl,
              embedPair2_10 _ _ _ _ hx_ne, hp_val]
        · by_cases hyR : y = yR_SG
          · rw [hxR, hyR, if_neg hx_ne.symm, if_pos rfl, if_neg hy_ne.symm, if_pos rfl,
                embedPair2_11 _ _ _ _ hx_ne hy_ne, hp_val]
          · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inr ⟨hyL, hyR⟩), if_neg hyL, if_neg hyR,
                mul_zero]
      · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inl ⟨hxL, hxR⟩), if_neg hxL, if_neg hxR,
            zero_mul]
  exact ⟨hnA, hnB, hA_eval, hB_eval, hinit⟩

private lemma phiFCC_branch_delta (G m_A m_B τ : ℝ) :
    deltaPhi4 (phiFCC_branch G m_A m_B τ) = G * m_A * m_B * τ * deltaG_FCC := by
  unfold deltaPhi4 phiFCC_branch phiFCC_pair Phi_FCC deltaG_FCC
  simp only [eq_self_iff_true, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]; ring

private lemma psiFCC_ent_eq_embed (G m_A m_B τ : ℝ) :
    psiFCC_ent G m_A m_B τ =
      embedPair2 xL_SG xR_SG yL_SG yR_SG (psi4Phase (phiFCC_branch G m_A m_B τ)) := by
  have hx_ne : xL_SG ≠ xR_SG := fcc_sg_distinct.1
  have hy_ne : yL_SG ≠ yR_SG := fcc_sg_distinct.2.1
  ext p; rcases p with ⟨x, y⟩
  unfold psiFCC_ent U_grav_FCC; rw [diagPhaseOp_mulVec, psiFCC_SG_prep.2.2.2.2]
  have hhalf : ∀ z : ℂ, z * psiPlusPair (0, 0) = (1 / 2 : ℂ) * z := fun z => by
    unfold psiPlusPair vecKron psiPlus2; rw [inv_sqrt2_sq_c]; ring
  have hp_eq : ∀ a b : Fin 2, psiPlusPair (a, b) = psiPlusPair (0, 0) := fun _ _ => rfl
  have hb00 : phiFCC_branch G m_A m_B τ (0, 0) = phiFCC_pair G m_A m_B τ (xL_SG, yL_SG) := by
    unfold phiFCC_branch; rw [if_pos rfl, if_pos rfl]
  have hb01 : phiFCC_branch G m_A m_B τ (0, 1) = phiFCC_pair G m_A m_B τ (xL_SG, yR_SG) := by
    unfold phiFCC_branch; rw [if_pos rfl, if_neg fin2_one_ne_zero]
  have hb10 : phiFCC_branch G m_A m_B τ (1, 0) = phiFCC_pair G m_A m_B τ (xR_SG, yL_SG) := by
    unfold phiFCC_branch; rw [if_neg fin2_one_ne_zero, if_pos rfl]
  have hb11 : phiFCC_branch G m_A m_B τ (1, 1) = phiFCC_pair G m_A m_B τ (xR_SG, yR_SG) := by
    unfold phiFCC_branch; rw [if_neg fin2_one_ne_zero, if_neg fin2_one_ne_zero]
  by_cases hxL : x = xL_SG
  · by_cases hyL : y = yL_SG
    · rw [hxL, hyL, embedPair2_00, embedPair2_00, psi4Phase_apply, hb00, hhalf]
    · by_cases hyR : y = yR_SG
      · rw [hxL, hyR, embedPair2_01 _ _ _ _ hy_ne, embedPair2_01 _ _ _ _ hy_ne, hp_eq, hhalf,
            psi4Phase_apply, hb01]
      · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inr ⟨hyL, hyR⟩), mul_zero]
        exact (embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inr ⟨hyL, hyR⟩)).symm
  · by_cases hxR : x = xR_SG
    · by_cases hyL : y = yL_SG
      · rw [hxR, hyL, embedPair2_10 _ _ _ _ hx_ne, embedPair2_10 _ _ _ _ hx_ne, hp_eq, hhalf,
            psi4Phase_apply, hb10]
      · by_cases hyR : y = yR_SG
        · rw [hxR, hyR, embedPair2_11 _ _ _ _ hx_ne hy_ne, embedPair2_11 _ _ _ _ hx_ne hy_ne,
              hp_eq, hhalf, psi4Phase_apply, hb11]
        · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inr ⟨hyL, hyR⟩), mul_zero]
          exact (embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inr ⟨hyL, hyR⟩)).symm
    · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inl ⟨hxL, hxR⟩), mul_zero]
      exact (embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inl ⟨hxL, hxR⟩)).symm

private lemma embedPair2_partialTraceB_purity
    (x0 x1 y0 y1 : FCC12) (hx : x0 ≠ x1) (hy : y0 ≠ y1) (ψ : Fin 2 × Fin 2 → ℂ) :
    Matrix.trace (partialTraceB (rhoPure (embedPair2 x0 x1 y0 y1 ψ)) *
        partialTraceB (rhoPure (embedPair2 x0 x1 y0 y1 ψ))) =
      Matrix.trace (partialTraceB (rhoPure ψ) * partialTraceB (rhoPure ψ)) := by
  set ρF := partialTraceB (rhoPure (embedPair2 x0 x1 y0 y1 ψ))
  have hρ2 : ∀ a b : Fin 2,
      partialTraceB (rhoPure ψ) a b = ψ (a, 0) * star (ψ (b, 0)) + ψ (a, 1) * star (ψ (b, 1)) := by
    intro a b
    simp only [partialTraceB, Matrix.of_apply, rhoPure, Matrix.vecMulVec_apply, Pi.star_apply,
      Fin.sum_univ_two]
  have hρF_sum : ∀ x x' : FCC12, ρF x x' =
      embedPair2 x0 x1 y0 y1 ψ (x, y0) * star (embedPair2 x0 x1 y0 y1 ψ (x', y0)) +
      embedPair2 x0 x1 y0 y1 ψ (x, y1) * star (embedPair2 x0 x1 y0 y1 ψ (x', y1)) := by
    intro x x'
    simp only [ρF, partialTraceB, Matrix.of_apply, rhoPure, Matrix.vecMulVec_apply, Pi.star_apply]
    exact fcc_sum_collapse2 y0 y1 hy _ (fun y hy0 hy1 => by
      rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inr ⟨hy0, hy1⟩), zero_mul])
  have h00 : ρF x0 x0 = partialTraceB (rhoPure ψ) 0 0 := by
    rw [hρF_sum, embedPair2_00, embedPair2_01 _ _ _ _ hy, hρ2]
  have h01 : ρF x0 x1 = partialTraceB (rhoPure ψ) 0 1 := by
    rw [hρF_sum, embedPair2_00, embedPair2_01 _ _ _ _ hy, embedPair2_10 _ _ _ _ hx,
        embedPair2_11 _ _ _ _ hx hy, hρ2]
  have h10 : ρF x1 x0 = partialTraceB (rhoPure ψ) 1 0 := by
    rw [hρF_sum, embedPair2_10 _ _ _ _ hx, embedPair2_11 _ _ _ _ hx hy, embedPair2_00,
        embedPair2_01 _ _ _ _ hy, hρ2]
  have h11 : ρF x1 x1 = partialTraceB (rhoPure ψ) 1 1 := by
    rw [hρF_sum, embedPair2_10 _ _ _ _ hx, embedPair2_11 _ _ _ _ hx hy, hρ2]
  have hzero : ∀ x x' : FCC12, ((x ≠ x0 ∧ x ≠ x1) ∨ (x' ≠ x0 ∧ x' ≠ x1)) → ρF x x' = 0 := by
    intro x x' h
    rw [hρF_sum]
    rcases h with ⟨hx0, hx1⟩ | ⟨hx0', hx1'⟩
    · rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx0, hx1⟩),
          embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx0, hx1⟩), zero_mul, zero_mul, add_zero]
    · rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx0', hx1'⟩),
          embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx0', hx1'⟩), star_zero, mul_zero,
          mul_zero, add_zero]
  have hcol : ∀ x : FCC12, (∑ x' : FCC12, ρF x x' * ρF x' x) =
      ρF x x0 * ρF x0 x + ρF x x1 * ρF x1 x := fun x =>
    fcc_sum_collapse2 x0 x1 hx _ (fun x' hx'0 hx'1 => by
      rw [hzero x x' (Or.inr ⟨hx'0, hx'1⟩), zero_mul])
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [fcc_sum_collapse2 x0 x1 hx _ (fun x hx0 hx1 => by
    rw [hcol, hzero x x0 (Or.inl ⟨hx0, hx1⟩), hzero x x1 (Or.inl ⟨hx0, hx1⟩), zero_mul, zero_mul,
        add_zero])]
  rw [hcol x0, hcol x1, h00, h01, h10, h11, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma embedFCC2_herm_and_mul (p0 p1 : FCC12) (hp : p0 ≠ p1)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedFCC2 p0 p1 M)ᴴ = embedFCC2 p0 p1 Mᴴ ∧
    embedFCC2 p0 p1 M * embedFCC2 p0 p1 N = embedFCC2 p0 p1 (M * N) ∧
    embedFCC2 p0 p1 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x y; rw [Matrix.conjTranspose_apply]
    by_cases hx0 : x = p0
    · rw [hx0]
      by_cases hy0 : y = p0
      · rw [hy0, embedFCC2_00, embedFCC2_00, Matrix.conjTranspose_apply]
      · by_cases hy1 : y = p1
        · rw [hy1, embedFCC2_01 _ _ hp, embedFCC2_10 _ _ hp, Matrix.conjTranspose_apply]
        · rw [embedFCC2_row0_off _ _ _ hy0 hy1, embedFCC2_off _ _ _ _ hy0 hy1,
              if_neg hy0, star_zero]
    · by_cases hx1 : x = p1
      · rw [hx1]
        by_cases hy0 : y = p0
        · rw [hy0, embedFCC2_10 _ _ hp, embedFCC2_01 _ _ hp, Matrix.conjTranspose_apply]
        · by_cases hy1 : y = p1
          · rw [hy1, embedFCC2_11 _ _ hp, embedFCC2_11 _ _ hp, Matrix.conjTranspose_apply]
          · rw [embedFCC2_row1_off _ _ _ hp hy0 hy1, embedFCC2_off _ _ _ _ hy0 hy1,
                if_neg hy1, star_zero]
      · by_cases hy0 : y = p0
        · rw [hy0, embedFCC2_row0_off _ _ _ hx0 hx1, embedFCC2_off _ _ _ _ hx0 hx1,
              if_neg hx0, star_zero]
        · by_cases hy1 : y = p1
          · rw [hy1, embedFCC2_row1_off _ _ _ hp hx0 hx1, embedFCC2_off _ _ _ _ hx0 hx1,
                if_neg hx1, star_zero]
          · rw [embedFCC2_off _ _ _ _ hx0 hx1, embedFCC2_off _ _ _ _ hy0 hy1]
            by_cases hxy : x = y
            · rw [if_pos hxy, if_pos hxy.symm, star_one]
            · rw [if_neg hxy, if_neg (Ne.symm hxy), star_zero]
  · ext x y; rw [Matrix.mul_apply]
    by_cases hx0 : x = p0
    · rw [hx0, fcc_sum_collapse2 p0 p1 hp _ (fun z hz0 hz1 => by
        rw [embedFCC2_row0_off _ _ _ hz0 hz1, zero_mul])]
      by_cases hy0 : y = p0
      · rw [hy0, embedFCC2_00, embedFCC2_00, embedFCC2_00, embedFCC2_01 _ _ hp,
            embedFCC2_10 _ _ hp, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hy1 : y = p1
        · rw [hy1, embedFCC2_00, embedFCC2_01 _ _ hp, embedFCC2_01 _ _ hp,
              embedFCC2_11 _ _ hp, embedFCC2_01 _ _ hp, Matrix.mul_apply, Fin.sum_univ_two]
        · rw [embedFCC2_row0_off _ _ _ hy0 hy1, embedFCC2_row0_off _ _ _ hy0 hy1,
              embedFCC2_row1_off _ _ _ hp hy0 hy1, mul_zero, mul_zero, add_zero]
    · by_cases hx1 : x = p1
      · rw [hx1, fcc_sum_collapse2 p0 p1 hp _ (fun z hz0 hz1 => by
          rw [embedFCC2_row1_off _ _ _ hp hz0 hz1, zero_mul])]
        by_cases hy0 : y = p0
        · rw [hy0, embedFCC2_10 _ _ hp, embedFCC2_00, embedFCC2_11 _ _ hp,
              embedFCC2_10 _ _ hp, embedFCC2_10 _ _ hp, Matrix.mul_apply, Fin.sum_univ_two]
        · by_cases hy1 : y = p1
          · rw [hy1, embedFCC2_10 _ _ hp, embedFCC2_01 _ _ hp, embedFCC2_11 _ _ hp,
                embedFCC2_11 _ _ hp, embedFCC2_11 _ _ hp, Matrix.mul_apply, Fin.sum_univ_two]
          · rw [embedFCC2_row0_off _ _ _ hy0 hy1, embedFCC2_row1_off _ _ _ hp hy0 hy1,
                embedFCC2_row1_off _ _ _ hp hy0 hy1, mul_zero, mul_zero, add_zero]
      · rw [Finset.sum_eq_single x]
        · rw [embedFCC2_off _ _ _ _ hx0 hx1, embedFCC2_off _ _ _ _ hx0 hx1,
              embedFCC2_off _ _ _ _ hx0 hx1, if_pos rfl, one_mul]
        · intro z _ hzx; rw [embedFCC2_off _ _ _ _ hx0 hx1, if_neg (Ne.symm hzx), zero_mul]
        · intro hxmem; exact absurd (Finset.mem_univ x) hxmem
  · ext x y; rw [Matrix.one_apply]
    by_cases hx0 : x = p0
    · rw [hx0]
      by_cases hy0 : y = p0
      · rw [hy0, embedFCC2_00, Matrix.one_apply, if_pos rfl, if_pos rfl]
      · by_cases hy1 : y = p1
        · rw [hy1, embedFCC2_01 _ _ hp, Matrix.one_apply, if_neg fin2_one_ne_zero.symm, if_neg hp]
        · rw [embedFCC2_row0_off _ _ _ hy0 hy1, if_neg (Ne.symm hy0)]
    · by_cases hx1 : x = p1
      · rw [hx1]
        by_cases hy0 : y = p0
        · rw [hy0, embedFCC2_10 _ _ hp, Matrix.one_apply, if_neg fin2_one_ne_zero, if_neg hp.symm]
        · by_cases hy1 : y = p1
          · rw [hy1, embedFCC2_11 _ _ hp, Matrix.one_apply, if_pos rfl, if_pos rfl]
          · rw [embedFCC2_row1_off _ _ _ hp hy0 hy1, if_neg (Ne.symm hy1)]
      · rw [embedFCC2_off _ _ _ _ hx0 hx1]

private lemma embedPair2_expVal_kron
    (x0 x1 y0 y1 : FCC12) (hx : x0 ≠ x1) (hy : y0 ≠ y1)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 × Fin 2 → ℂ) :
    expVal ((embedFCC2 x0 x1 A) ⊗ₖ (embedFCC2 y0 y1 B)) (embedPair2 x0 x1 y0 y1 ψ) =
      expVal (A ⊗ₖ B) ψ := by
  have hmv : ((embedFCC2 x0 x1 A) ⊗ₖ (embedFCC2 y0 y1 B)) *ᵥ (embedPair2 x0 x1 y0 y1 ψ) =
      embedPair2 x0 x1 y0 y1 ((A ⊗ₖ B) *ᵥ ψ) := by
    ext p; rcases p with ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
    have hinner_y : ∀ x' : FCC12,
        (∑ y' : FCC12, (embedFCC2 x0 x1 A x x' * embedFCC2 y0 y1 B y y') *
          embedPair2 x0 x1 y0 y1 ψ (x', y')) =
          embedFCC2 x0 x1 A x x' *
            (embedFCC2 y0 y1 B y y0 * embedPair2 x0 x1 y0 y1 ψ (x', y0) +
             embedFCC2 y0 y1 B y y1 * embedPair2 x0 x1 y0 y1 ψ (x', y1)) := fun x' => by
      rw [fcc_sum_collapse2 y0 y1 hy _ (fun y' hy'0 hy'1 => by
        rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inr ⟨hy'0, hy'1⟩), mul_zero])]
      ring
    simp_rw [hinner_y]
    rw [fcc_sum_collapse2 x0 x1 hx _ (fun x' hx'0 hx'1 => by
      rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx'0, hx'1⟩),
          embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx'0, hx'1⟩)]; ring)]
    rw [embedPair2_00, embedPair2_01 _ _ _ _ hy, embedPair2_10 _ _ _ _ hx,
        embedPair2_11 _ _ _ _ hx hy]
    have hrhs : ∀ a b : Fin 2, ((A ⊗ₖ B) *ᵥ ψ) (a, b) =
        A a 0 * (B b 0 * ψ (0, 0) + B b 1 * ψ (0, 1)) +
        A a 1 * (B b 0 * ψ (1, 0) + B b 1 * ψ (1, 1)) := fun a b => by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Fin.sum_univ_two]; ring
    by_cases hx0 : x = x0
    · by_cases hy0 : y = y0
      · rw [hx0, hy0, embedPair2_00, hrhs 0 0, embedFCC2_00, embedFCC2_01 _ _ hx,
            embedFCC2_00, embedFCC2_01 _ _ hy]
      · by_cases hy1 : y = y1
        · rw [hx0, hy1, embedPair2_01 _ _ _ _ hy, hrhs 0 1, embedFCC2_00,
              embedFCC2_01 _ _ hx, embedFCC2_10 _ _ hy, embedFCC2_11 _ _ hy]
        · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inr ⟨hy0, hy1⟩),
              embedFCC2_off y0 y1 y y0 hy0 hy1, embedFCC2_off y0 y1 y y1 hy0 hy1]
          simp only [hy0, hy1, ↓reduceIte]; ring
    · by_cases hx1 : x = x1
      · by_cases hy0 : y = y0
        · rw [hx1, hy0, embedPair2_10 _ _ _ _ hx, hrhs 1 0, embedFCC2_10 _ _ hx,
              embedFCC2_11 _ _ hx, embedFCC2_00, embedFCC2_01 _ _ hy]
        · by_cases hy1 : y = y1
          · rw [hx1, hy1, embedPair2_11 _ _ _ _ hx hy, hrhs 1 1, embedFCC2_10 _ _ hx,
                embedFCC2_11 _ _ hx, embedFCC2_10 _ _ hy, embedFCC2_11 _ _ hy]
          · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inr ⟨hy0, hy1⟩),
                embedFCC2_off y0 y1 y y0 hy0 hy1, embedFCC2_off y0 y1 y y1 hy0 hy1]
            simp only [hy0, hy1, ↓reduceIte]; ring
      · rw [embedPair2_eq_zero_of_ne _ _ _ _ _ (Or.inl ⟨hx0, hx1⟩),
            embedFCC2_off x0 x1 x x0 hx0 hx1, embedFCC2_off x0 x1 x x1 hx0 hx1]
        simp only [hx0, hx1, ↓reduceIte]; ring
  have hc : cInner (embedPair2 x0 x1 y0 y1 ψ) (embedPair2 x0 x1 y0 y1 ((A ⊗ₖ B) *ᵥ ψ)) =
      cInner ψ ((A ⊗ₖ B) *ᵥ ψ) := by
    unfold cInner
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ x : FCC12,
        (∑ y : FCC12, star (embedPair2 x0 x1 y0 y1 ψ (x, y)) *
          embedPair2 x0 x1 y0 y1 ((A ⊗ₖ B) *ᵥ ψ) (x, y)) =
          star (embedPair2 x0 x1 y0 y1 ψ (x, y0)) *
            embedPair2 x0 x1 y0 y1 ((A ⊗ₖ B) *ᵥ ψ) (x, y0) +
          star (embedPair2 x0 x1 y0 y1 ψ (x, y1)) *
            embedPair2 x0 x1 y0 y1 ((A ⊗ₖ B) *ᵥ ψ) (x, y1) :=
      fun x => fcc_sum_collapse2 y0 y1 hy _ (fun y hy0 hy1 => by
        rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 _ (Or.inr ⟨hy0, hy1⟩), star_zero, zero_mul])
    simp_rw [hinner]
    rw [fcc_sum_collapse2 x0 x1 hx _ (fun x hx0 hx1 => by
      rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx0, hx1⟩),
          embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx0, hx1⟩),
          star_zero, zero_mul, zero_mul, add_zero])]
    rw [embedPair2_00, embedPair2_01 _ _ _ _ hy, embedPair2_10 _ _ _ _ hx,
        embedPair2_11 _ _ _ _ hx hy, embedPair2_00, embedPair2_01 _ _ _ _ hy,
        embedPair2_10 _ _ _ _ hx, embedPair2_11 _ _ _ _ hx hy, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
  unfold expVal; rw [hmv, hc]

private lemma embedPair2_normSq
    (x0 x1 y0 y1 : FCC12) (hx : x0 ≠ x1) (hy : y0 ≠ y1) (ψ : Fin 2 × Fin 2 → ℂ) :
    cNormSq (embedPair2 x0 x1 y0 y1 ψ) = cNormSq ψ := by
  unfold cNormSq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hinner : ∀ x : FCC12,
      (∑ y : FCC12, ‖embedPair2 x0 x1 y0 y1 ψ (x, y)‖ ^ 2) =
        ‖embedPair2 x0 x1 y0 y1 ψ (x, y0)‖ ^ 2 + ‖embedPair2 x0 x1 y0 y1 ψ (x, y1)‖ ^ 2 :=
    fun x => fcc_sum_collapse2 y0 y1 hy _ (fun y hy0 hy1 => by
      rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inr ⟨hy0, hy1⟩), norm_zero, sq, mul_zero])
  simp_rw [hinner]
  rw [fcc_sum_collapse2 x0 x1 hx _ (fun x hx0 hx1 => by
    rw [embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx0, hx1⟩),
        embedPair2_eq_zero_of_ne x0 x1 y0 y1 ψ (Or.inl ⟨hx0, hx1⟩), norm_zero, sq, mul_zero,
        add_zero])]
  rw [embedPair2_00, embedPair2_01 _ _ _ _ hy, embedPair2_10 _ _ _ _ hx,
      embedPair2_11 _ _ _ _ hx hy, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma embedPair2_nonsep
    (x0 x1 y0 y1 : FCC12) (hx : x0 ≠ x1) (hy : y0 ≠ y1) (φ : Fin 2 × Fin 2 → ℝ)
    (hne : Complex.exp ((deltaPhi4 φ : ℂ) * Complex.I) ≠ 1) :
    ¬ (∃ u v : FCC12 → ℂ, embedPair2 x0 x1 y0 y1 (psi4Phase φ) = vecKron u v) := by
  rintro ⟨u, v, huv⟩
  apply hne
  let u2 : Fin 2 → ℂ := fun a => if a = 0 then u x0 else u x1
  let v2 : Fin 2 → ℂ := fun b => if b = 0 then v y0 else v y1
  have h2 : psi4Phase φ = vecKron u2 v2 := by
    ext p; rcases p with ⟨a, b⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · have h := congrFun huv (x0, y0)
      rw [embedPair2_00] at h; exact h
    · have h := congrFun huv (x0, y1)
      rw [embedPair2_01 _ _ _ _ hy] at h
      simpa only [vecKron, u2, v2, eq_self_iff_true, show ((1 : Fin 2) = 0) = False by decide,
        ↓reduceIte] using h
    · have h := congrFun huv (x1, y0)
      rw [embedPair2_10 _ _ _ _ hx] at h
      simpa only [vecKron, u2, v2, eq_self_iff_true, show ((1 : Fin 2) = 0) = False by decide,
        ↓reduceIte] using h
    · have h := congrFun huv (x1, y1)
      rw [embedPair2_11 _ _ _ _ hx hy] at h
      simpa only [vecKron, u2, v2, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte] using h
  exact (psi4Phase_separable_iff _).mp ⟨u2, v2, h2⟩

/-- **Theorem 2 (`FCC12_DiscretePoissonGravity_TwoBodyEntanglement`, `CRY-099` clean-crystal link):**
Directly connects `DoubleSlitAndSternGerlach.U_SG_split` spatial superposition on `FCC12` (`864` sites)
with `NewtonAndRedshift.Phi_FCC` (`green0FCC`): pairwise distinct sites `xL_SG, xR_SG, yL_SG, yR_SG`,
exact rational `deltaG_FCC = 148323252351683 / 1794693103683480 > 0`, unitary `U_grav_FCC` evolution,
`864 × 864` reduced purity `(3 + cos Δφ_FCC) / 4` (`1/2 < 1` at `τ_π`), full `FCC12 × FCC12`
non-separability, and lifted `864^2 × 864^2` Pauli Bell-CHSH `2 √2 > 2`. -/
theorem FCC12_DiscretePoissonGravity_TwoBodyEntanglement :
    (xL_SG ≠ xR_SG ∧ yL_SG ≠ yR_SG ∧
     xL_SG ≠ yL_SG ∧ xL_SG ≠ yR_SG ∧ xR_SG ≠ yL_SG ∧ xR_SG ≠ yR_SG ∧
     normSq2 psiFCC_SG_A = 1 ∧ normSq2 psiFCC_SG_B = 1 ∧
     psiFCC_init = embedPair2 xL_SG xR_SG yL_SG yR_SG psiPlusPair ∧
     deltaG_FCC = (148323252351683 : ℝ) / (1794693103683480 : ℝ) ∧
     0 < deltaG_FCC ∧ deltaG_FCC ≠ 0) ∧
    (∀ (G m_A m_B τ : ℝ), 0 < G → 0 < m_A → 0 < m_B → 0 < τ →
      let U := U_grav_FCC G m_A m_B τ
      let Ψ := psiFCC_ent G m_A m_B τ
      let Δφ := deltaPhi4 (phiFCC_branch G m_A m_B τ)
      let ρ_A := partialTraceB (rhoPure Ψ)
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ χ : FCC12 × FCC12 → ℂ, cNormSq (U *ᵥ χ) = cNormSq χ) ∧
      cNormSq Ψ = 1 ∧
      Δφ = G * m_A * m_B * τ * deltaG_FCC ∧
      0 < Δφ ∧
      ρ_Aᴴ = ρ_A ∧
      Matrix.trace ρ_A = 1 ∧
      Matrix.trace (ρ_A * ρ_A) = (((3 + Real.cos Δφ) / 4 : ℝ) : ℂ) ∧
      (Matrix.trace (ρ_A * ρ_A)).re = (3 + Real.cos Δφ) / 4 ∧
      (Complex.exp ((Δφ : ℂ) * Complex.I) ≠ 1 → ¬ (∃ u v : FCC12 → ℂ, Ψ = vecKron u v))) ∧
    (∀ (G m_A m_B : ℝ), 0 < G → 0 < m_A → 0 < m_B →
      let τ := tau_FCC_pi G m_A m_B
      let φb := phiFCC_branch G m_A m_B τ
      let Ψ := psiFCC_ent G m_A m_B τ
      let ρ_A := partialTraceB (rhoPure Ψ)
      let A0 := (embedFCC2 xL_SG xR_SG (bmvA0 φb)) ⊗ₖ (1 : Matrix FCC12 FCC12 ℂ)
      let A1 := (embedFCC2 xL_SG xR_SG bmvA1) ⊗ₖ (1 : Matrix FCC12 FCC12 ℂ)
      let B0 := (1 : Matrix FCC12 FCC12 ℂ) ⊗ₖ (embedFCC2 yL_SG yR_SG (bmvB0 φb))
      let B1 := (1 : Matrix FCC12 FCC12 ℂ) ⊗ₖ (embedFCC2 yL_SG yR_SG (bmvB1 φb))
      0 < τ ∧
      deltaPhi4 φb = Real.pi ∧
      (Matrix.trace (ρ_A * ρ_A)).re = (1 / 2 : ℝ) ∧
      (Matrix.trace (ρ_A * ρ_A)).re < 1 ∧
      ¬ (∃ u v : FCC12 → ℂ, Ψ = vecKron u v) ∧
      (A0ᴴ = A0 ∧ A0 * A0 = 1 ∧ A1ᴴ = A1 ∧ A1 * A1 = 1 ∧
       B0ᴴ = B0 ∧ B0 * B0 = 1 ∧ B1ᴴ = B1 ∧ B1 * B1 = 1 ∧
       A0 * B0 = B0 * A0 ∧ A0 * B1 = B1 * A0 ∧ A1 * B0 = B0 * A1 ∧ A1 * B1 = B1 * A1) ∧
      expVal (chshOp A0 A1 B0 B1) Ψ = 2 * Real.sqrt 2 ∧
      2 < expVal (chshOp A0 A1 B0 B1) Ψ) := by
  have hd := fcc_sg_distinct
  have hx := hd.1; have hy := hd.2.1
  have hprep := psiFCC_SG_prep
  refine ⟨⟨hx, hy, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
      hprep.1, hprep.2.1, hprep.2.2.2.2, deltaG_FCC_eq, deltaG_FCC_pos, deltaG_FCC_pos.ne'⟩, ?_, ?_⟩
  · intro G m_A m_B τ hG hmA hmB hτ U Ψ Δφ ρ_A
    obtain ⟨hU1, hU2⟩ := diagPhaseOp_unitary (phiFCC_pair G m_A m_B τ)
    have hΨ_eq : Ψ = embedPair2 xL_SG xR_SG yL_SG yR_SG (psi4Phase (phiFCC_branch G m_A m_B τ)) :=
      psiFCC_ent_eq_embed G m_A m_B τ
    have hnorm : cNormSq Ψ = 1 := by
      rw [hΨ_eq, embedPair2_normSq xL_SG xR_SG yL_SG yR_SG hx hy, psi4Phase_normSq]
    have hΔφ_eq : Δφ = G * m_A * m_B * τ * deltaG_FCC := phiFCC_branch_delta G m_A m_B τ
    have hΔφ_pos : 0 < Δφ := by rw [hΔφ_eq]; exact mul_pos (by positivity) deltaG_FCC_pos
    have hno := CleanCrystal_BipartiteNoSignalling_PartialTrace_E12AndQubit.1 (rhoPure Ψ)
    have hpur : Matrix.trace (ρ_A * ρ_A) = (((3 + Real.cos Δφ) / 4 : ℝ) : ℂ) := by
      dsimp only [ρ_A]
      rw [hΨ_eq, embedPair2_partialTraceB_purity xL_SG xR_SG yL_SG yR_SG hx hy, psi4Phase_purity]
    refine ⟨hU1, hU2, fun χ => diagPhaseOp_normSq _ χ, hnorm, hΔφ_eq, hΔφ_pos,
      (hno.1 (rhoPure_herm Ψ)).1, by rw [hno.2.1.1, rhoPure_trace, hnorm, Complex.ofReal_one],
      hpur, by rw [hpur, Complex.ofReal_re], fun hexp => ?_⟩
    rw [hΨ_eq]; exact embedPair2_nonsep xL_SG xR_SG yL_SG yR_SG hx hy _ hexp
  · intro G m_A m_B hG hmA hmB τ φb Ψ ρ_A A0 A1 B0 B1
    have hτ_pos : 0 < τ := by
      dsimp only [τ]; unfold tau_FCC_pi
      have habs : 0 < |deltaG_FCC| := abs_pos.mpr deltaG_FCC_pos.ne'
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hΔφ_pi : deltaPhi4 φb = Real.pi := by
      dsimp only [φb]; rw [phiFCC_branch_delta]; dsimp only [τ]; unfold tau_FCC_pi
      rw [abs_of_pos deltaG_FCC_pos]; field_simp [hG.ne', hmA.ne', hmB.ne', deltaG_FCC_pos.ne']
    have hΨ_eq : Ψ = embedPair2 xL_SG xR_SG yL_SG yR_SG (psi4Phase φb) := psiFCC_ent_eq_embed G m_A m_B τ
    have hpur_re : (Matrix.trace (ρ_A * ρ_A)).re = (1 / 2 : ℝ) := by
      have hpur_eq : Matrix.trace (ρ_A * ρ_A) = (((3 + Real.cos (deltaPhi4 φb)) / 4 : ℝ) : ℂ) := by
        dsimp only [ρ_A]
        rw [hΨ_eq, embedPair2_partialTraceB_purity xL_SG xR_SG yL_SG yR_SG hx hy, psi4Phase_purity]
      rw [hpur_eq, Complex.ofReal_re, hΔφ_pi, Real.cos_pi]; norm_num
    have hexp_ne : Complex.exp ((deltaPhi4 φb : ℂ) * Complex.I) ≠ 1 := by
      rw [hΔφ_pi, Complex.exp_pi_mul_I]; norm_num
    have hnonsep : ¬ (∃ u v : FCC12 → ℂ, Ψ = vecKron u v) := by
      rw [hΨ_eq]; exact embedPair2_nonsep xL_SG xR_SG yL_SG yR_SG hx hy _ hexp_ne
    obtain ⟨⟨hA0_2, hA0_sq⟩, ⟨hA1_2, hA1_sq⟩, ⟨hB0_2, hB0_sq⟩, ⟨hB1_2, hB1_sq⟩⟩ := bmvObs_herm_sq φb
    have hEA0 := embedFCC2_herm_and_mul xL_SG xR_SG hx (bmvA0 φb) (bmvA0 φb)
    have hEA1 := embedFCC2_herm_and_mul xL_SG xR_SG hx bmvA1 bmvA1
    have hEB0 := embedFCC2_herm_and_mul yL_SG yR_SG hy (bmvB0 φb) (bmvB0 φb)
    have hEB1 := embedFCC2_herm_and_mul yL_SG yR_SG hy (bmvB1 φb) (bmvB1 φb)
    have hObs : A0ᴴ = A0 ∧ A0 * A0 = 1 ∧ A1ᴴ = A1 ∧ A1 * A1 = 1 ∧
        B0ᴴ = B0 ∧ B0 * B0 = 1 ∧ B1ᴴ = B1 ∧ B1 * B1 = 1 ∧
        A0 * B0 = B0 * A0 ∧ A0 * B1 = B1 * A0 ∧ A1 * B0 = B0 * A1 ∧ A1 * B1 = B1 * A1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.conjTranspose_kronecker, hEA0.1, hA0_2, Matrix.conjTranspose_one]
      · rw [← Matrix.mul_kronecker_mul, hEA0.2.1, hA0_sq, hEA0.2.2, Matrix.one_mul, Matrix.one_kronecker_one]
      · rw [Matrix.conjTranspose_kronecker, hEA1.1, hA1_2, Matrix.conjTranspose_one]
      · rw [← Matrix.mul_kronecker_mul, hEA1.2.1, hA1_sq, hEA1.2.2, Matrix.one_mul, Matrix.one_kronecker_one]
      · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hEB0.1, hB0_2]
      · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEB0.2.1, hB0_sq, hEB0.2.2, Matrix.one_kronecker_one]
      · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hEB1.1, hB1_2]
      · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEB1.2.1, hB1_sq, hEB1.2.2, Matrix.one_kronecker_one]
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    have hCHSH_eq : expVal (chshOp A0 A1 B0 B1) Ψ =
        expVal (chshOp ((bmvA0 φb) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (bmvA1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB0 φb))
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB1 φb))) (psi4Phase φb) := by
      dsimp only [chshOp, A0, A1, B0, B1]
      rw [expVal_sub, expVal_add, expVal_add, expVal_sub, expVal_add, expVal_add]
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hΨ_eq]
      simp only [embedPair2_expVal_kron xL_SG xR_SG yL_SG yR_SG hx hy]
    obtain ⟨hval, hgt2⟩ := psi4Phase_chsh_at_pi φb hΔφ_pi
    rw [← hCHSH_eq] at hval hgt2
    exact ⟨hτ_pos, hΔφ_pi, hpur_re, by linarith, hnonsep, hObs, hval, hgt2⟩


/-! ## §4 Combined Clean-Crystal Headline Theorem (`CRY-099` / `QUA-042`) -/

/-- **Combined Headline Theorem (`CRY-099` / `QUA-042`):**
Continuum BMV Newtonian gravitational entanglement (`Phi_N`) and discrete `FCC12` (`864`-site)
periodic Poisson gravitational entanglement (`Phi_FCC` + `U_SG_split`) in one clean-crystal theorem. -/
theorem GravityEntanglement_BMVPhase_ReducedPurity_CHSH2Sqrt2_And_FCC12DiscretePoisson :
    (∀ (G m_A m_B τ D d : ℝ),
      0 < G → 0 < m_A → 0 < m_B → 0 < τ → 0 < d → d < D →
      let ψ := psi_BMV G m_A m_B τ D d
      let Δφ := deltaPhi4 (bmvGravPhase G m_A m_B τ D d)
      let ρ_A := partialTraceB (rhoPure ψ)
      cNormSq ψ = 1 ∧
      Δφ = G * m_A * m_B * τ * (2 * d ^ 2 / (D * (D ^ 2 - d ^ 2))) ∧
      (Matrix.trace (ρ_A * ρ_A)).re = (3 + Real.cos Δφ) / 4 ∧
      ((∃ u v : Fin 2 → ℂ, ψ = vecKron u v) ↔ Complex.exp ((Δφ : ℂ) * Complex.I) = 1)) ∧
    (∀ (G m_A m_B D d : ℝ),
      0 < G → 0 < m_A → 0 < m_B → 0 < d → d < D →
      let τ := tau_BMV_pi G m_A m_B D d
      let φ := bmvGravPhase G m_A m_B τ D d
      let ψ := psi_BMV G m_A m_B τ D d
      let ρ_A := partialTraceB (rhoPure ψ)
      let A0 := (bmvA0 φ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      let A1 := bmvA1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      let B0 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB0 φ)
      let B1 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (bmvB1 φ)
      ρ_A = (1 / 2 : ℂ) • 1 ∧
      (Matrix.trace (ρ_A * ρ_A)).re = (1 / 2 : ℝ) ∧
      expVal (chshOp A0 A1 B0 B1) ψ = 2 * Real.sqrt 2 ∧
      2 < expVal (chshOp A0 A1 B0 B1) ψ ∧
      (∀ {Λ : Type} [Fintype Λ] (p a0 a1 b0 b1 : Λ → ℝ),
        (∀ l, 0 ≤ p l) → ∑ l, p l = 1 →
        (∀ l, |a0 l| ≤ 1) → (∀ l, |a1 l| ≤ 1) → (∀ l, |b0 l| ≤ 1) → (∀ l, |b1 l| ≤ 1) →
        |lhvCorr p a0 b0 + lhvCorr p a0 b1 + lhvCorr p a1 b0 - lhvCorr p a1 b1| ≤ 2)) ∧
    (normSq2 psiFCC_SG_A = 1 ∧ normSq2 psiFCC_SG_B = 1 ∧
     deltaG_FCC = (148323252351683 : ℝ) / (1794693103683480 : ℝ) ∧ 0 < deltaG_FCC ∧
     ∀ (G m_A m_B : ℝ), 0 < G → 0 < m_A → 0 < m_B →
      let τ := tau_FCC_pi G m_A m_B
      let φb := phiFCC_branch G m_A m_B τ
      let Ψ := psiFCC_ent G m_A m_B τ
      let ρ_A := partialTraceB (rhoPure Ψ)
      let A0 := (embedFCC2 xL_SG xR_SG (bmvA0 φb)) ⊗ₖ (1 : Matrix FCC12 FCC12 ℂ)
      let A1 := (embedFCC2 xL_SG xR_SG bmvA1) ⊗ₖ (1 : Matrix FCC12 FCC12 ℂ)
      let B0 := (1 : Matrix FCC12 FCC12 ℂ) ⊗ₖ (embedFCC2 yL_SG yR_SG (bmvB0 φb))
      let B1 := (1 : Matrix FCC12 FCC12 ℂ) ⊗ₖ (embedFCC2 yL_SG yR_SG (bmvB1 φb))
      (Matrix.trace (ρ_A * ρ_A)).re = (1 / 2 : ℝ) ∧
      ¬ (∃ u v : FCC12 → ℂ, Ψ = vecKron u v) ∧
      expVal (chshOp A0 A1 B0 B1) Ψ = 2 * Real.sqrt 2 ∧
      2 < expVal (chshOp A0 A1 B0 B1) Ψ) := by
  have h1 := BMV_GravitationalPhase_ReducedDensityPurity_And_CHSHViolation
  have h2 := FCC12_DiscretePoissonGravity_TwoBodyEntanglement
  refine ⟨?_, ?_, h2.1.2.2.2.2.2.2.1, h2.1.2.2.2.2.2.2.2.1,
      h2.1.2.2.2.2.2.2.2.2.2.1, h2.1.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro G m_A m_B τ D d hG hmA hmB hτ hd hdD
    have h := h1.1 G m_A m_B τ D d hG hmA hmB hτ hd hdD
    exact ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro G m_A m_B D d hG hmA hmB hd hdD
    have h := h1.2 G m_A m_B D d hG hmA hmB hd hdD
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      fun {Λ} _ p a0 a1 b0 b1 hp hs ha0 ha1 hb0 hb1 =>
        (h.2.2.2.2.2.2.2.2.2.2 p a0 a1 b0 b1 hp hs ha0 ha1 hb0 hb1).1⟩
  · intro G m_A m_B hG hmA hmB
    have h := h2.2.2 G m_A m_B hG hmA hmB
    exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

#print axioms BMV_GravitationalPhase_ReducedDensityPurity_And_CHSHViolation
#print axioms FCC12_DiscretePoissonGravity_TwoBodyEntanglement

end Reached.GravityEntanglement

#print axioms Reached.GravityEntanglement.GravityEntanglement_BMVPhase_ReducedPurity_CHSH2Sqrt2_And_FCC12DiscretePoisson
