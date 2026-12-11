import Mathlib
import Physics.Stack.Turn
import Physics.SpaceTime.Core
import Physics.SpaceTime.PauliAndOscillator
import Reached.PathIntegralAndAharonovBohm
import Reached.ThermodynamicsAndBoltzmann
import Reached.HorizonThermodynamics
import Reached.PlancksLaw
import Reached.SchwarzschildAndEinstein
import Reached.QuaternionicE1GravityAndHorizonWalk
import Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes
import Physics.Gravity.E10KasnerBilliard
import Reached.ReversibleComputationAndLandauer
import Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo

/-!
# Casini Quantum Bekenstein Bound (`CRY-182`), Second Law in Time (`CRY-175`), Holographic Bound (`CRY-178`), and `3+1D` Stefan-Boltzmann / Tripartite Page Closure

**Records:** CRY-142, CRY-175, CRY-176, CRY-178, CRY-179, CRY-182, CRY-479
**Shows:**
- **§1 (`Casini_QuantumRelativeEntropy_BekensteinBound_And_SpeciesContrast`, `CRY-182`):**
- Full non-commuting finite-dimensional Hermitian `vnEntropyMat`, `gibbsMat`, and `qRelEntropy`.
- Exact Klein inequality `0 <= qRelEntropy rho sigma` with strict equality iff `rho = sigma` (for any normalized `PosSemidef` `rho` and faithful `sigma`), proved without circular GSL assumptions.
- Exact Casini (2008) modular bound `vnEntropyMat rho - vnEntropyMat sigma <= 2 * pi * R * (Tr(rho H) - Tr(sigma H))` with equality iff `rho = sigma`, instantiated on a non-commuting `2 x 2` qubit witness, `H_PG v`, `Even32`, and `FCCBrillouin864`, plus `N_sp`-sector additivity (species-problem immunity) and honest.
- **§2 (`SecondLawInTime_UnitaryInvariance_Pinching_DPI_Spohn_And_FCC12`, `CRY-175`):**
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Gravity/E10KasnerBilliard, Reached/BigBangHeatDeathCMBAndArrowOfTime, Reached/CasiniBekensteinSecondLawAndHolography,.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/CasiniBekensteinSecondLawAndHolography] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/CasiniBekensteinSecondLawAndHolography, Reached/QuaternionicE1GravityAndHorizonWalk, Reached/Z5AnarchyDW45EscapeAndBlochHorizonNoGo] is a top-down target specification.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/CasiniBekensteinSecondLawAndHolography, Reached/NonDegenerateDTFlavorNoGoAndUnitaryPageCurve] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Reached.CasiniBekensteinSecondLawAndHolography

open Physics.SpaceTime Physics.Gravity Physics.Particles

open Matrix BigOperators Filter Topology MeasureTheory Set
open scoped Kronecker Topology ComplexOrder
open Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Physics.SpaceTime.PauliAndOscillator
open Reached.PathIntegralAndAharonovBohm
open Reached.ThermodynamicsAndBoltzmann
open Reached.HorizonThermodynamics
open Reached.PlancksLaw
open Reached.SchwarzschildAndEinstein
open Reached.QuaternionicE1GravityAndHorizonWalk
open Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve
open Reached.Why3Plus1SpinStatisticsAndEverettLoopholes
open Physics.Gravity.E10KasnerBilliard
open Reached.ReversibleComputationAndLandauer
open Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo
open Reached.LightConeAndLocality

/-! ## §0 Shared Tactical & Spectral Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma peschelEntropy_congr_loc {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hEq : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    peschelEntropy A hA = peschelEntropy B hB := by
  subst hEq; rfl

private lemma hermitian_unitary_conj {ι : Type} [Fintype ι] [DecidableEq ι]
    (U ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) :
    (U * ρ * Uᴴ).IsHermitian := by
  dsimp only [Matrix.IsHermitian]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hρ.eq, Matrix.mul_assoc]

private lemma unitary_doublyStochastic {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) :
    IsDoublyStochastic (Matrix.of fun i j : ι => ‖U i j‖ ^ 2) :=
  CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.2.1.2.2.1.2.1
    U hUL hUR

private lemma gibbsDist_isProbDist_loc {S : Type} [Fintype S] [Nonempty S]
    (E : S → ℝ) (β : ℝ) :
    IsProbDist (gibbsDist E β) ∧ (∀ s : S, 0 < gibbsDist E β s) := by
  have hZ : 0 < Z_part E β :=
    Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty
  have hpos : ∀ s : S, 0 < gibbsDist E β s := fun s => div_pos (Real.exp_pos _) hZ
  have hsum : ∑ s : S, gibbsDist E β s = 1 := by
    unfold gibbsDist
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  exact ⟨⟨fun s => (hpos s).le, hsum⟩, hpos⟩

private lemma hermitian_trace_eq_sum_re {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A.trace.re = ∑ i : ι, hA.eigenvalues i := by
  have htr := congrArg Complex.re hA.trace_eq_sum_eigenvalues
  simpa using htr

private lemma isProbDist_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    IsProbDist hρ.eigenvalues := by
  refine ⟨fun i => hρ_psd.eigenvalues_nonneg i, ?_⟩
  rw [← hermitian_trace_eq_sum_re ρ hρ, hρ_tr, Complex.one_re]

private lemma trace_spectral_pair {ι : Type} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (a b : ι → ℝ) :
    let A := U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ
    let B := V * Matrix.diagonal (fun j => (b j : ℂ)) * Vᴴ
    (A * B).trace = ((∑ i : ι, ∑ j : ι, ‖(Uᴴ * V) i j‖ ^ 2 * a i * b j : ℝ) : ℂ) := by
  intro A B
  let Da : Matrix ι ι ℂ := Matrix.diagonal (fun i => (a i : ℂ))
  let Db : Matrix ι ι ℂ := Matrix.diagonal (fun j => (b j : ℂ))
  let W : Matrix ι ι ℂ := Uᴴ * V
  have hW_dag : Wᴴ = Vᴴ * U := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hAB : A * B = U * (Da * W * Db) * Vᴴ := by
    dsimp only [A, B, Da, Db, W]
    simp only [Matrix.mul_assoc]
  have htr : (A * B).trace = (Da * W * Db * Wᴴ).trace := by
    rw [hAB, Matrix.trace_mul_cycle U (Da * W * Db) Vᴴ, ← hW_dag,
      Matrix.trace_mul_comm Wᴴ (Da * W * Db)]
  have hDWD : ∀ i j : ι, (Da * W * Db) i j = (a i : ℂ) * W i j * (b j : ℂ) := fun i j => by
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, hDWD i j, Complex.star_def]
  have hnorm : starRingEnd ℂ (W i j) * W i j = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  calc (a i : ℂ) * W i j * (b j : ℂ) * starRingEnd ℂ (W i j)
      = (starRingEnd ℂ (W i j) * W i j) * ((a i : ℂ) * (b j : ℂ)) := by ring
    _ = ((‖W i j‖ ^ 2 : ℝ) : ℂ) * ((a i : ℂ) * (b j : ℂ)) := by rw [hnorm]
    _ = ((‖W i j‖ ^ 2 * a i * b j : ℝ) : ℂ) := by push_cast; ring

private lemma herm_spectral_mat_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have hsp := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
  exact hsp

private lemma herm_trace_pair {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.re = ∑ i : ι, ∑ j : ι,
      ‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hB.eigenvectorUnitary : Matrix ι ι ℂ)) i j‖ ^ 2 *
      hA.eigenvalues i * hB.eigenvalues j := by
  have htr := trace_spectral_pair (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    (hB.eigenvectorUnitary : Matrix ι ι ℂ) hA.eigenvalues hB.eigenvalues
  rw [← herm_spectral_mat_eq A hA, ← herm_spectral_mat_eq B hB] at htr
  have hre := congrArg Complex.re htr
  rw [Complex.ofReal_re] at hre
  exact hre


/-! ## §1 Non-Circular Operator-Algebraic Casini Quantum Bekenstein Bound (`CRY-182`) -/

/-- Finite-dimensional Hermitian von Neumann entropy `S(rho) = sum_i (-lambda_i log lambda_i)`. -/
noncomputable def vnEntropyMat {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i : ι, Real.negMulLog (hρ.eigenvalues i)

/-- Spectral Gibbs-Rindler density matrix `sigma(H, beta) = exp(-beta H) / Z(H, beta)` constructed
via `H`'s unitary eigenbasis and `ThermodynamicsAndBoltzmann.gibbsDist`. -/
noncomputable def gibbsMat {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  U * Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ)) * Uᴴ

/-- Quantum relative entropy `D(rho || sigma) = Tr(rho log rho) - Tr(rho log sigma)` expressed
in the joint eigenbases `U = U_rho^dag * U_sigma`. -/
noncomputable def qRelEntropy {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  let U := (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix ι ι ℂ)
  ∑ i : ι, ∑ j : ι, ‖U i j‖ ^ 2 *
    (hρ.eigenvalues i * Real.log (hρ.eigenvalues i) - hρ.eigenvalues i * Real.log (hσ.eigenvalues j))

/-- Every spectral Gibbs matrix `gibbsMat H hH beta` is Hermitian. -/
lemma gibbsMat_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat H hH β).IsHermitian := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ))
  have hD : D.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ =>
      by simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  exact hermitian_unitary_conj U D hD

private lemma gibbsMat_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat H hH β).PosSemidef := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ))
  have hD_nn : ∀ j : ι, 0 ≤ (gibbsDist hH.eigenvalues β j : ℂ) := fun j =>
    Complex.zero_le_real.mpr <| by
      unfold gibbsDist Z_part
      exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hD_nn
  exact hD_psd.mul_mul_conjTranspose_same U

private lemma gibbsMat_trace {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat H hH β).trace = 1 := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUL : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hgsum : ∑ j : ι, gibbsDist hH.eigenvalues β j = 1 :=
    (gibbsDist_isProbDist_loc hH.eigenvalues β).1.2
  unfold gibbsMat
  dsimp only
  rw [Matrix.trace_mul_cycle, show Uᴴ * U = 1 from hUL, Matrix.one_mul, Matrix.trace_diagonal,
    ← Complex.ofReal_sum, hgsum, Complex.ofReal_one]

private lemma gibbsMat_eigenvalues_multiset {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) :
    let hσ := gibbsMat_isHermitian H hH β
    Multiset.map hσ.eigenvalues Finset.univ.val =
      Multiset.map (gibbsDist hH.eigenvalues β) Finset.univ.val ∧
    (∀ i : ι, ∃ j : ι, hσ.eigenvalues i = gibbsDist hH.eigenvalues β j) ∧
    (∀ i : ι, 0 < hσ.eigenvalues i) ∧
    (∀ f : ℝ → ℝ, ∑ i : ι, f (hσ.eigenvalues i) = ∑ j : ι, f (gibbsDist hH.eigenvalues β j)) := by
  intro hσ
  let σ := gibbsMat H hH β
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUL : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hchar : σ.charpoly = ∏ j : ι, (Polynomial.X - Polynomial.C (gibbsDist hH.eigenvalues β j : ℂ)) := by
    have hmul : σ.charpoly =
        (Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ))).charpoly := by
      unfold σ gibbsMat
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUL, Matrix.one_mul]
    rw [hmul, Matrix.charpoly_diagonal]
  have hroots : Multiset.map (RCLike.ofReal ∘ hσ.eigenvalues) Finset.univ.val =
      Multiset.map (fun j : ι => (gibbsDist hH.eigenvalues β j : ℂ)) Finset.univ.val := by
    rw [← hσ.roots_charpoly_eq_eigenvalues, hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hm_re : Multiset.map hσ.eigenvalues Finset.univ.val =
      Multiset.map (gibbsDist hH.eigenvalues β) Finset.univ.val := by
    have hm := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using hm
  have hmem : ∀ i : ι, ∃ j : ι, hσ.eigenvalues i = gibbsDist hH.eigenvalues β j := by
    intro i
    have hi : hσ.eigenvalues i ∈ Multiset.map (gibbsDist hH.eigenvalues β) Finset.univ.val := by
      rw [← hm_re]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rcases Multiset.mem_map.mp hi with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  have hpos : ∀ i : ι, 0 < hσ.eigenvalues i := by
    intro i
    obtain ⟨j, hj⟩ := hmem i
    rw [hj]
    exact (gibbsDist_isProbDist_loc hH.eigenvalues β).2 j
  have hsum : ∀ f : ℝ → ℝ, ∑ i : ι, f (hσ.eigenvalues i) = ∑ j : ι, f (gibbsDist hH.eigenvalues β j) := by
    intro f
    have hm_f := congrArg (fun m => (Multiset.map f m).sum) hm_re
    rw [Multiset.map_map, Multiset.map_map] at hm_f
    rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
    exact hm_f
  exact ⟨hm_re, hmem, hpos, hsum⟩

private noncomputable def evalMatPoly {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Polynomial ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k : ℂ) • A ^ k

private lemma pow_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (d : ι → ℝ) (k : ℕ) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) ^ k =
      U * Matrix.diagonal (fun i => (d i : ℂ) ^ k) * Uᴴ := by
  induction k with
  | zero =>
    simp [Matrix.diagonal_one, hUR]
  | succ k ih =>
    rw [pow_succ, ih]
    have hD : Matrix.diagonal (fun i => (d i : ℂ) ^ k) * Matrix.diagonal (fun i => (d i : ℂ)) =
        Matrix.diagonal (fun i => (d i : ℂ) ^ (k + 1)) := by
      rw [Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      rw [pow_succ]
    calc (U * Matrix.diagonal (fun i => (d i : ℂ) ^ k) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
        = U * Matrix.diagonal (fun i => (d i : ℂ) ^ k) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (d i : ℂ) ^ k) *
            Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by
          rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (d i : ℂ) ^ (k + 1)) * Uᴴ := by rw [hD]

private lemma evalMatPoly_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Polynomial ℝ) (U : Matrix ι ι ℂ) (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1) (d : ι → ℝ) :
    evalMatPoly Q (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => ((Polynomial.eval (d i) Q : ℝ) : ℂ)) * Uᴴ := by
  unfold evalMatPoly
  have hpow : ∀ k : ℕ, (Q.coeff k : ℂ) • (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) ^ k =
      U * ((Q.coeff k : ℂ) • Matrix.diagonal (fun i => (d i : ℂ) ^ k)) * Uᴴ := by
    intro k
    rw [pow_conj_unitary U hUL hUR d k, ← Matrix.smul_mul, ← Matrix.mul_smul]
  simp_rw [hpow, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1; congr 1
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Polynomial.eval_eq_sum_range, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  · simp only [hij, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private lemma lagrange_interp_finset (S : Finset ℝ) (f : ℝ → ℝ) :
    ∃ Q : Polynomial ℝ, ∀ x ∈ S, Q.eval x = f x := by
  classical
  let lagTerm : ℝ → Polynomial ℝ := fun s =>
    Polynomial.C (f s) *
      ∏ t ∈ S.erase s, ((Polynomial.X - Polynomial.C t) * Polynomial.C (s - t)⁻¹)
  refine ⟨∑ s ∈ S, lagTerm s, fun x hx => ?_⟩
  have hL : ∀ s ∈ S, (lagTerm s).eval x = if s = x then f x else 0 := by
    intro s hs
    dsimp only [lagTerm]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    by_cases hsx : s = x
    · subst hsx
      have hprod : (∏ t ∈ S.erase s,
          Polynomial.eval s ((Polynomial.X - Polynomial.C t) * Polynomial.C (s - t)⁻¹)) = 1 := by
        refine Finset.prod_eq_one fun t ht => ?_
        have hne : t ≠ s := (Finset.mem_erase.mp ht).1
        have hsub : s - t ≠ 0 := sub_ne_zero.mpr hne.symm
        simp [Polynomial.eval_sub, Polynomial.eval_mul, mul_inv_cancel₀ hsub]
      rw [hprod, mul_one]
      simp only [↓reduceIte]
    · have hx_er : x ∈ S.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsx, hx⟩
      have hprod : (∏ t ∈ S.erase s,
          Polynomial.eval x ((Polynomial.X - Polynomial.C t) * Polynomial.C (s - t)⁻¹)) = 0 := by
        refine Finset.prod_eq_zero hx_er ?_
        simp [Polynomial.eval_sub, Polynomial.eval_mul]
      rw [hprod, mul_zero]
      simp only [hsx, ↓reduceIte]
  rw [Polynomial.eval_finsetSum, Finset.sum_congr rfl hL, Finset.sum_ite_eq']
  simp [hx]

private lemma gibbsMat_log_pairing {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H ρ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (β : ℝ) :
    let hσ := gibbsMat_isHermitian H hH β
    ∑ i : ι, ∑ j : ι,
      ‖((hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) i j‖ ^ 2 *
        hρ.eigenvalues i * Real.log (hσ.eigenvalues j) =
    ∑ i : ι, ∑ j : ι,
      ‖((hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix ι ι ℂ)) i j‖ ^ 2 *
        hρ.eigenvalues i * Real.log (gibbsDist hH.eigenvalues β j) := by
  intro hσ
  let σ := gibbsMat H hH β
  let S : Finset ℝ := Finset.univ.image (gibbsDist hH.eigenvalues β)
  obtain ⟨Q, hQ⟩ := lagrange_interp_finset S Real.log
  have hQ_eig : ∀ j : ι, Polynomial.eval (hσ.eigenvalues j) Q = Real.log (hσ.eigenvalues j) := by
    intro j
    obtain ⟨k, hk⟩ := (gibbsMat_eigenvalues_multiset H hH β).2.1 j
    apply hQ
    rw [hk]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hQ_g : ∀ j : ι, Polynomial.eval (gibbsDist hH.eigenvalues β j) Q =
      Real.log (gibbsDist hH.eigenvalues β j) := fun j =>
    hQ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let Uσ : Matrix ι ι ℂ := (hσ.eigenvectorUnitary : Matrix ι ι ℂ)
  let UH : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let Uρ : Matrix ι ι ℂ := (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hL_mat : evalMatPoly Q σ =
      Uσ * Matrix.diagonal (fun j => (Real.log (hσ.eigenvalues j) : ℂ)) * Uσᴴ := by
    have h1 := evalMatPoly_conj_unitary Q Uσ (Unitary.coe_star_mul_self hσ.eigenvectorUnitary)
      (Unitary.coe_mul_star_self hσ.eigenvectorUnitary) hσ.eigenvalues
    rw [← herm_spectral_mat_eq σ hσ] at h1
    rw [h1]
    congr 1; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, hQ_eig]
    · simp only [Matrix.diagonal_apply_ne _ hij]
  have hR_mat : evalMatPoly Q σ =
      UH * Matrix.diagonal (fun j => (Real.log (gibbsDist hH.eigenvalues β j) : ℂ)) * UHᴴ := by
    have h1 := evalMatPoly_conj_unitary Q UH (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
      (Unitary.coe_mul_star_self hH.eigenvectorUnitary) (gibbsDist hH.eigenvalues β)
    have hσ_def : UH * Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ)) * UHᴴ = σ := rfl
    rw [hσ_def] at h1
    rw [h1]
    congr 1; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, hQ_g]
    · simp only [Matrix.diagonal_apply_ne _ hij]
  have hmat_eq : Uσ * Matrix.diagonal (fun j => (Real.log (hσ.eigenvalues j) : ℂ)) * Uσᴴ =
      UH * Matrix.diagonal (fun j => (Real.log (gibbsDist hH.eigenvalues β j) : ℂ)) * UHᴴ :=
    hL_mat.symm.trans hR_mat
  have htr1 := trace_spectral_pair Uρ Uσ hρ.eigenvalues (fun j => Real.log (hσ.eigenvalues j))
  have htr2 := trace_spectral_pair Uρ UH hρ.eigenvalues
    (fun j => Real.log (gibbsDist hH.eigenvalues β j))
  rw [← herm_spectral_mat_eq ρ hρ, hmat_eq] at htr1
  rw [← herm_spectral_mat_eq ρ hρ] at htr2
  have hre := congrArg Complex.re (htr1.symm.trans htr2)
  rw [Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

private lemma qRelEntropy_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) :
    qRelEntropy ρ ρ hρ hρ = 0 := by
  unfold qRelEntropy
  have hU1 : (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hρ.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  rw [hU1]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp only [sub_self, mul_zero]
  · simp only [Matrix.one_apply_ne hij, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]

private lemma klein_inequality_hermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (hσ_pos : ∀ j : ι, 0 < hσ.eigenvalues j) (hσ_tr : σ.trace = 1) :
    0 ≤ qRelEntropy ρ σ hρ hσ ∧ (qRelEntropy ρ σ hρ hσ = 0 ↔ ρ = σ) := by
  let Uρ : Matrix ι ι ℂ := (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
  let Uσ : Matrix ι ι ℂ := (hσ.eigenvectorUnitary : Matrix ι ι ℂ)
  let U : Matrix ι ι ℂ := Uρᴴ * Uσ
  have hUρ_L : Uρᴴ * Uρ = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hUρ_R : Uρ * Uρᴴ = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hUσ_L : Uσᴴ * Uσ = 1 := Unitary.coe_star_mul_self hσ.eigenvectorUnitary
  have hUσ_R : Uσ * Uσᴴ = 1 := Unitary.coe_mul_star_self hσ.eigenvectorUnitary
  have hU_L : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uρ Uρᴴ Uσ, hUρ_R, Matrix.one_mul, hUσ_L]
  have hU_R : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uσ Uσᴴ Uρ, hUσ_R, Matrix.one_mul, hUρ_L]
  let M : Matrix ι ι ℝ := Matrix.of fun i j => ‖U i j‖ ^ 2
  have hM : IsDoublyStochastic M := unitary_doublyStochastic U hU_L hU_R
  have hp_nn : ∀ i : ι, 0 ≤ hρ.eigenvalues i := fun i => hρ_psd.eigenvalues_nonneg i
  have hp_sum : ∑ i : ι, hρ.eigenvalues i = 1 := by
    rw [← hermitian_trace_eq_sum_re ρ hρ, hρ_tr, Complex.one_re]
  have hq_sum : ∑ j : ι, hσ.eigenvalues j = 1 := by
    rw [← hermitian_trace_eq_sum_re σ hσ, hσ_tr, Complex.one_re]
  let term : ι → ι → ℝ := fun i j =>
    M i j * (hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
      hρ.eigenvalues i * Real.log (hσ.eigenvalues j) -
      (hρ.eigenvalues i - hσ.eigenvalues j))
  have hkl_val : ∀ i j : ι,
      hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
        hρ.eigenvalues i * Real.log (hσ.eigenvalues j) -
        (hρ.eigenvalues i - hσ.eigenvalues j) =
      hσ.eigenvalues j *
        ((hρ.eigenvalues i / hσ.eigenvalues j) * Real.log (hρ.eigenvalues i / hσ.eigenvalues j) -
          (hρ.eigenvalues i / hσ.eigenvalues j - 1)) := by
    intro i j
    have hq : 0 < hσ.eigenvalues j := hσ_pos j
    rcases (hp_nn i).eq_or_lt with hp0 | hp_pos
    · rw [← hp0]
      simp only [zero_mul, zero_div, Real.log_zero, sub_zero, zero_sub, mul_one, neg_neg]
    · rw [Real.log_div hp_pos.ne' hq.ne']
      field_simp [hq.ne']
  have hterm_nn : ∀ i j : ι, 0 ≤ term i j := by
    intro i j
    dsimp only [term]
    rw [hkl_val i j]
    have hineq := Real.self_sub_one_le_mul_log (div_nonneg (hp_nn i) (hσ_pos j).le)
    exact mul_nonneg (hM.1 i j) (mul_nonneg (hσ_pos j).le (sub_nonneg.mpr hineq))
  have hdiff0 : ∑ i : ι, ∑ j : ι, M i j * (hρ.eigenvalues i - hσ.eigenvalues j) = 0 := by
    have hpt : ∀ i j : ι, M i j * (hρ.eigenvalues i - hσ.eigenvalues j) =
        M i j * hρ.eigenvalues i - M i j * hσ.eigenvalues j := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have h1 : ∑ i : ι, ∑ j : ι, M i j * hρ.eigenvalues i = 1 := by
      have hm : ∀ i : ι, (∑ j : ι, M i j * hρ.eigenvalues i) = hρ.eigenvalues i := fun i => by
        rw [← Finset.sum_mul, hM.2.1 i, one_mul]
      simp_rw [hm, hp_sum]
    have h2 : ∑ i : ι, ∑ j : ι, M i j * hσ.eigenvalues j = 1 := by
      rw [Finset.sum_comm]
      have hm : ∀ j : ι, (∑ i : ι, M i j * hσ.eigenvalues j) = hσ.eigenvalues j := fun j => by
        rw [← Finset.sum_mul, hM.2.2 j, one_mul]
      simp_rw [hm, hq_sum]
    rw [h1, h2, sub_self]
  have hsum_eq : ∑ i : ι, ∑ j : ι, term i j = qRelEntropy ρ σ hρ hσ := by
    have hpt : ∀ i j : ι, term i j =
        M i j * (hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
          hρ.eigenvalues i * Real.log (hσ.eigenvalues j)) -
        M i j * (hρ.eigenvalues i - hσ.eigenvalues j) := fun i j => by dsimp [term]; ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    rw [hdiff0, sub_zero]
    rfl
  have hge : 0 ≤ qRelEntropy ρ σ hρ hσ := by
    rw [← hsum_eq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j
  refine ⟨hge, ⟨fun hq0 => ?_, ?_⟩⟩
  · rw [← hsum_eq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)] at hq0
    have hij_eig : ∀ i j : ι, U i j ≠ 0 → hρ.eigenvalues i = hσ.eigenvalues j := by
      intro i j hUne
      have hterm0 : term i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hterm_nn i j')).mp (hq0 i (Finset.mem_univ i))
          j (Finset.mem_univ j)
      have hM_pos : 0 < M i j := sq_pos_of_pos (norm_pos_iff.mpr hUne)
      dsimp only [term] at hterm0
      rw [hkl_val i j] at hterm0
      have hfac0 : hσ.eigenvalues j *
          ((hρ.eigenvalues i / hσ.eigenvalues j) * Real.log (hρ.eigenvalues i / hσ.eigenvalues j) -
            (hρ.eigenvalues i / hσ.eigenvalues j - 1)) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left hM_pos.ne'
      have hlog0 : (hρ.eigenvalues i / hσ.eigenvalues j) *
          Real.log (hρ.eigenvalues i / hσ.eigenvalues j) -
          (hρ.eigenvalues i / hσ.eigenvalues j - 1) = 0 :=
        (mul_eq_zero.mp hfac0).resolve_left (hσ_pos j).ne'
      by_contra hne
      have hdiv_ne : hρ.eigenvalues i / hσ.eigenvalues j ≠ 1 := fun h1 =>
        hne ((div_eq_one_iff_eq (hσ_pos j).ne').mp h1)
      have hlt := Real.self_sub_one_lt_mul_log (div_nonneg (hp_nn i) (hσ_pos j).le) hdiv_ne
      linarith
    have hcomm : Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * U =
        U * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hU0 : U i j = 0
      · simp [hU0]
      · rw [hij_eig i j hU0, mul_comm]
    have hconj : Uρ * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * U) * Uσᴴ =
        Uρ * (U * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))) * Uσᴴ := by
      rw [hcomm]
    have hL : Uρ * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * U) * Uσᴴ = ρ := by
      dsimp only [U]
      calc Uρ * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * (Uρᴴ * Uσ)) * Uσᴴ
          = Uρ * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uρᴴ * (Uσ * Uσᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = Uρ * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uρᴴ := by
              rw [hUσ_R, Matrix.mul_one]
        _ = ρ := (herm_spectral_mat_eq ρ hρ).symm
    have hR : Uρ * (U * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))) * Uσᴴ = σ := by
      dsimp only [U]
      calc Uρ * ((Uρᴴ * Uσ) * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))) * Uσᴴ
          = (Uρ * Uρᴴ) * (Uσ * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * Uσᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = σ := by rw [hUρ_R, Matrix.one_mul, ← herm_spectral_mat_eq σ hσ]
    exact hL.symm.trans (hconj.trans hR)
  · rintro rfl
    have heq_h : hσ = hρ := Subsingleton.elim _ _
    rw [heq_h]
    exact qRelEntropy_self ρ hρ

private lemma casini_relEntropy_identity {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H ρ : Matrix ι ι ℂ) (R : ℝ)
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (_hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    let β := 2 * Real.pi * R
    let σ := gibbsMat H hH β
    let hσ := gibbsMat_isHermitian H hH β
    qRelEntropy ρ σ hρ hσ =
      2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) -
        (vnEntropyMat ρ hρ - vnEntropyMat σ hσ) := by
  intro β σ hσ
  have hZ_pos : 0 < Z_part hH.eigenvalues β :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  let Uρ : Matrix ι ι ℂ := (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
  let Uσ : Matrix ι ι ℂ := (hσ.eigenvectorUnitary : Matrix ι ι ℂ)
  let UH : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUρ_L : Uρᴴ * Uρ = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hUρ_R : Uρ * Uρᴴ = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hUσ_L : Uσᴴ * Uσ = 1 := Unitary.coe_star_mul_self hσ.eigenvectorUnitary
  have hUσ_R : Uσ * Uσᴴ = 1 := Unitary.coe_mul_star_self hσ.eigenvectorUnitary
  have hUH_L : UHᴴ * UH = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUH_R : UH * UHᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hMρσ := unitary_doublyStochastic (Uρᴴ * Uσ)
    (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uρ Uρᴴ Uσ, hUρ_R, Matrix.one_mul, hUσ_L])
    (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uσ Uσᴴ Uρ, hUσ_R, Matrix.one_mul, hUρ_L])
  have hMρH := unitary_doublyStochastic (Uρᴴ * UH)
    (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uρ Uρᴴ UH, hUρ_R, Matrix.one_mul, hUH_L])
    (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc UH UHᴴ Uρ, hUH_R, Matrix.one_mul, hUρ_L])
  have hp_sum : ∑ i : ι, hρ.eigenvalues i = 1 := by
    rw [← hermitian_trace_eq_sum_re ρ hρ, hρ_tr, Complex.one_re]
  have hq_sum : ∑ j : ι, gibbsDist hH.eigenvalues β j = 1 :=
    (gibbsDist_isProbDist_loc hH.eigenvalues β).1.2
  have h1 : (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 *
      (hρ.eigenvalues i * Real.log (hρ.eigenvalues i))) = -vnEntropyMat ρ hρ := by
    have hrow : ∀ i : ι, (∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 *
        (hρ.eigenvalues i * Real.log (hρ.eigenvalues i))) =
        hρ.eigenvalues i * Real.log (hρ.eigenvalues i) := fun i => by
      rw [← Finset.sum_mul]
      have hr : ∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 = 1 := hMρσ.2.1 i
      rw [hr, one_mul]
    simp_rw [hrow]
    unfold vnEntropyMat
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.negMulLog]
  have hlog_g : ∀ j : ι, Real.log (gibbsDist hH.eigenvalues β j) =
      -β * hH.eigenvalues j - Real.log (Z_part hH.eigenvalues β) := fun j => by
    unfold gibbsDist
    rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  have htr_ρH : (ρ * H).trace.re = ∑ i : ι, ∑ j : ι,
      ‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i * hH.eigenvalues j :=
    herm_trace_pair ρ H hρ hH
  have htr_σH : (σ * H).trace.re = ∑ j : ι, gibbsDist hH.eigenvalues β j * hH.eigenvalues j := by
    have hmul : σ * H = UH * Matrix.diagonal
        (fun j => ((gibbsDist hH.eigenvalues β j * hH.eigenvalues j : ℝ) : ℂ)) * UHᴴ := by
      have hH_eq := herm_spectral_mat_eq H hH
      have hσ_eq : σ = UH * Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ)) * UHᴴ := rfl
      rw [hσ_eq]
      nth_rw 2 [hH_eq]
      calc UH * Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ)) * UHᴴ *
            (UH * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * UHᴴ)
          = UH * Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ)) * (UHᴴ * UH) *
              Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * UHᴴ := by
                simp only [Matrix.mul_assoc]
        _ = UH * (Matrix.diagonal (fun j => (gibbsDist hH.eigenvalues β j : ℂ)) *
              Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))) * UHᴴ := by
                rw [hUH_L, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
        _ = UH * Matrix.diagonal
              (fun j => ((gibbsDist hH.eigenvalues β j * hH.eigenvalues j : ℝ) : ℂ)) * UHᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 1; congr 1; ext j; push_cast; rfl
    rw [hmul, Matrix.trace_mul_cycle, hUH_L, Matrix.one_mul, Matrix.trace_diagonal,
      ← Complex.ofReal_sum, Complex.ofReal_re]
  have h2 : (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 *
      (hρ.eigenvalues i * Real.log (hσ.eigenvalues j))) =
      -β * (ρ * H).trace.re - Real.log (Z_part hH.eigenvalues β) := by
    have hpair := gibbsMat_log_pairing H ρ hH hρ β
    have hpt1 : ∀ i j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 * (hρ.eigenvalues i * Real.log (hσ.eigenvalues j)) =
        ‖(Uρᴴ * Uσ) i j‖ ^ 2 * hρ.eigenvalues i * Real.log (hσ.eigenvalues j) := fun _ _ => by ring
    have hpt2 : ∀ i j : ι, ‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i *
          Real.log (gibbsDist hH.eigenvalues β j) =
        -β * (‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i * hH.eigenvalues j) -
          Real.log (Z_part hH.eigenvalues β) * (‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i) := by
      intro i j
      rw [hlog_g j]
      ring
    have hL_eq : (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 *
          (hρ.eigenvalues i * Real.log (hσ.eigenvalues j))) =
        ∑ i : ι, ∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 * hρ.eigenvalues i * Real.log (hσ.eigenvalues j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt1 i j
    rw [hL_eq]
    change (∑ i : ι, ∑ j : ι,
      ‖((hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) i j‖ ^ 2 *
        hρ.eigenvalues i * Real.log (hσ.eigenvalues j)) = _
    rw [hpair]
    change (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i *
      Real.log (gibbsDist hH.eigenvalues β j)) = _
    have hsplit2 : (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i *
          Real.log (gibbsDist hH.eigenvalues β j)) =
        (∑ i : ι, ∑ j : ι, -β * (‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i * hH.eigenvalues j)) -
        (∑ i : ι, ∑ j : ι,
          Real.log (Z_part hH.eigenvalues β) * (‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => hpt2 i j
    rw [hsplit2]
    have hfac1 : (∑ i : ι, ∑ j : ι, -β * (‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i * hH.eigenvalues j)) =
        -β * ∑ i : ι, ∑ j : ι, ‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i * hH.eigenvalues j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hfac2 : (∑ i : ι, ∑ j : ι,
          Real.log (Z_part hH.eigenvalues β) * (‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i)) =
        Real.log (Z_part hH.eigenvalues β) *
          ∑ i : ι, ∑ j : ι, ‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hnorm_sum : (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i) = 1 := by
      have hm : ∀ i : ι, (∑ j : ι, ‖(Uρᴴ * UH) i j‖ ^ 2 * hρ.eigenvalues i) = hρ.eigenvalues i :=
        fun i => by
          rw [← Finset.sum_mul]
          have hr : ∑ j : ι, ‖(Uρᴴ * UH) i j‖ ^ 2 = 1 := hMρH.2.1 i
          rw [hr, one_mul]
      simp_rw [hm, hp_sum]
    rw [hfac1, hfac2, ← htr_ρH, hnorm_sum, mul_one]
  have hSσ : vnEntropyMat σ hσ = β * (σ * H).trace.re + Real.log (Z_part hH.eigenvalues β) := by
    unfold vnEntropyMat
    rw [(gibbsMat_eigenvalues_multiset H hH β).2.2.2 Real.negMulLog]
    have ht : ∀ j : ι, Real.negMulLog (gibbsDist hH.eigenvalues β j) =
        β * (gibbsDist hH.eigenvalues β j * hH.eigenvalues j) +
          Real.log (Z_part hH.eigenvalues β) * gibbsDist hH.eigenvalues β j := by
      intro j
      simp only [Real.negMulLog, hlog_g j]
      ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, mul_one, ← htr_σH]
  have hsplit : qRelEntropy ρ σ hρ hσ =
      (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 * (hρ.eigenvalues i * Real.log (hρ.eigenvalues i))) -
      (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 * (hρ.eigenvalues i * Real.log (hσ.eigenvalues j))) := by
    unfold qRelEntropy
    dsimp only
    change (∑ i : ι, ∑ j : ι, ‖(Uρᴴ * Uσ) i j‖ ^ 2 *
      (hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
        hρ.eigenvalues i * Real.log (hσ.eigenvalues j))) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, h1, h2, hSσ]
  dsimp only [β]
  ring

private lemma casini_bekenstein_bound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H ρ : Matrix ι ι ℂ) (R : ℝ)
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    let σ := gibbsMat H hH (2 * Real.pi * R)
    let hσ := gibbsMat_isHermitian H hH (2 * Real.pi * R)
    vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤
      2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) ∧
    (vnEntropyMat ρ hρ - vnEntropyMat σ hσ =
      2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) ↔ ρ = σ) := by
  intro σ hσ
  have hid := casini_relEntropy_identity H ρ R hH hρ hρ_psd hρ_tr
  dsimp only at hid
  change qRelEntropy ρ σ hρ hσ = _ at hid
  have hkl := klein_inequality_hermitian ρ σ hρ hσ hρ_psd hρ_tr
    (gibbsMat_eigenvalues_multiset H hH (2 * Real.pi * R)).2.2.1
    (gibbsMat_trace H hH (2 * Real.pi * R))
  refine ⟨by linarith [hkl.1], ?_⟩
  rw [← hkl.2, hid]
  constructor <;> intro h <;> linarith

private lemma noncommuting_qubit_casini_witness (R : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
    ∃ (hH : H.IsHermitian) (hρ : ρ.IsHermitian),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ * H ≠ H * ρ ∧
      let σ := gibbsMat H hH (2 * Real.pi * R)
      let hσ := gibbsMat_isHermitian H hH (2 * Real.pi * R)
      vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤
        2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) := by
  intro H ρ
  have hH : H.IsHermitian := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [H, Matrix.conjTranspose_apply]
  have hρ : ρ.IsHermitian := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [ρ, Matrix.conjTranspose_apply]
  let X : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ); 0, 0]
  have hXX : Xᴴ * X = ρ := by
    have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [X, ρ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hinv2]
  have hρ_psd : ρ.PosSemidef := by
    rw [← hXX]
    exact Matrix.posSemidef_conjTranspose_mul_self X
  have hρ_tr : ρ.trace = 1 := by
    simp [ρ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have hnc : ρ * H ≠ H * ρ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [ρ, H, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨hH, hρ, hρ_psd, hρ_tr, hnc, (casini_bekenstein_bound H ρ R hH hρ hρ_psd hρ_tr).1⟩

private lemma unsubtracted_species_violation_and_casini_immunity
    (N_sp : ℕ) (hN : 0 < N_sp) (E R : ℝ) :
    let H : Matrix (Fin N_sp) (Fin N_sp) ℂ := (E : ℂ) • (1 : Matrix (Fin N_sp) (Fin N_sp) ℂ)
    let ρ : Matrix (Fin N_sp) (Fin N_sp) ℂ :=
      ((1 / (N_sp : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N_sp) (Fin N_sp) ℂ)
    ∃ (hH : H.IsHermitian) (hρ : ρ.IsHermitian),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      vnEntropyMat ρ hρ = Real.log (N_sp : ℝ) ∧
      gibbsMat H hH (2 * Real.pi * R) = ρ ∧
      vnEntropyMat ρ hρ - vnEntropyMat (gibbsMat H hH (2 * Real.pi * R))
        (gibbsMat_isHermitian H hH (2 * Real.pi * R)) = 0 ∧
      (Real.exp (2 * Real.pi * E * R) < (N_sp : ℝ) →
        bekensteinBound E R < vnEntropyMat ρ hρ) := by
  intro H ρ
  let : Nonempty (Fin N_sp) := Fin.pos_iff_nonempty.mp hN
  have hNR : (0 : ℝ) < (N_sp : ℝ) := Nat.cast_pos.mpr hN
  have hH : H.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [H, hij, eq_comm, Matrix.conjTranspose_apply]
  have hρ : ρ.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [ρ, hij, eq_comm, Matrix.conjTranspose_apply]
  have hρ_diag : ρ = Matrix.diagonal (fun _ : Fin N_sp => ((1 / (N_sp : ℝ) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [ρ, hij]
  have hρ_psd : ρ.PosSemidef := by
    rw [hρ_diag]
    exact Matrix.posSemidef_diagonal_iff.mpr fun _ => Complex.zero_le_real.mpr (by positivity)
  have hρ_tr : ρ.trace = 1 := by
    rw [hρ_diag, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_one_div_cancel hNR.ne',
      Complex.ofReal_one]
  have hρ_eigs : ∀ i : Fin N_sp, hρ.eigenvalues i = 1 / (N_sp : ℝ) := by
    intro i
    have hmul : ρ *ᵥ ⇑(hρ.eigenvectorBasis i) = (1 / (N_sp : ℝ)) • ⇑(hρ.eigenvectorBasis i) := by
      ext k
      simp [ρ, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.real_smul]
    rw [hρ.eigenvalues_eq i, hmul, dotProduct_smul, RCLike.smul_re,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hρ.eigenvectorBasis.orthonormal.1 i]
    simp
  have hS_eq : vnEntropyMat ρ hρ = Real.log (N_sp : ℝ) := by
    unfold vnEntropyMat
    simp_rw [hρ_eigs]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp [hNR.ne']
  have hH_eigs : ∀ i : Fin N_sp, hH.eigenvalues i = E := by
    intro i
    have hmul : H *ᵥ ⇑(hH.eigenvectorBasis i) = E • ⇑(hH.eigenvectorBasis i) := by
      ext k
      simp [H, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.real_smul]
    rw [hH.eigenvalues_eq i, hmul, dotProduct_smul, RCLike.smul_re,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i]
    simp
  have hg_eq : gibbsMat H hH (2 * Real.pi * R) = ρ := by
    let β := 2 * Real.pi * R
    have hZ : Z_part hH.eigenvalues β = (N_sp : ℝ) * Real.exp (-β * E) := by
      unfold Z_part
      simp_rw [hH_eigs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg : ∀ j : Fin N_sp, gibbsDist hH.eigenvalues (2 * Real.pi * R) j = 1 / (N_sp : ℝ) :=
      fun j => by
        unfold gibbsDist
        change Real.exp (-β * hH.eigenvalues j) / Z_part hH.eigenvalues β = 1 / (N_sp : ℝ)
        rw [hH_eigs j, hZ, div_eq_mul_inv, mul_inv, mul_comm (N_sp : ℝ)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul, one_div]
    unfold gibbsMat
    dsimp only
    simp_rw [hg]
    have hdiag1 : Matrix.diagonal (fun _ : Fin N_sp => ((1 / (N_sp : ℝ) : ℝ) : ℂ)) =
        ((1 / (N_sp : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N_sp) (Fin N_sp) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hUH_R : (hH.eigenvectorUnitary : Matrix (Fin N_sp) (Fin N_sp) ℂ) *
        (hH.eigenvectorUnitary : Matrix (Fin N_sp) (Fin N_sp) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUH_R]
  have hcasini_zero : vnEntropyMat ρ hρ - vnEntropyMat (gibbsMat H hH (2 * Real.pi * R))
      (gibbsMat_isHermitian H hH (2 * Real.pi * R)) = 0 := by
    have hsub := ((casini_bekenstein_bound H ρ R hH hρ hρ_psd hρ_tr).2).mpr hg_eq.symm
    have htr_diff : (ρ * H).trace.re - (gibbsMat H hH (2 * Real.pi * R) * H).trace.re = 0 := by
      rw [hg_eq, sub_self]
    rw [htr_diff, mul_zero] at hsub
    exact hsub
  refine ⟨hH, hρ, hρ_psd, hρ_tr, hS_eq, hg_eq, hcasini_zero, fun hexp => ?_⟩
  rw [hS_eq]
  unfold bekensteinBound
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

/-- **Headline Theorem 1 (`Casini_QuantumRelativeEntropy_BekensteinBound_And_SpeciesContrast`, `CRY-182`, `shape, not a result`):**
1. Non-circular operator-algebraic Klein inequality on finite-dimensional Hermitian matrices:
   for any `rho`, `sigma` satisfying `rho.PosSemidef`, `rho.trace = 1`, `forall j, 0 < hsigma.eigenvalues j`,
   and `sigma.trace = 1`, `0 <= qRelEntropy rho sigma` with strict equality `qRelEntropy rho sigma = 0 <-> rho = sigma`.
2. Casini (2008) quantum Bekenstein bound: for ANY Hamiltonian `H` (`hH`), radius `R`, and
   normalized density matrix `rho` (`hρ_psd`, `rho.trace = 1`),
   `qRelEntropy rho sigma = 2 * pi * R * ((rho * H).trace.re - (sigma * H).trace.re) - (vnEntropyMat rho - vnEntropyMat sigma)`
   where `sigma = gibbsMat H hH (2 * pi * R)`, hence `vnEntropyMat rho - vnEntropyMat sigma <= 2 * pi * R * ((rho * H).trace.re - (sigma * H).trace.re)`
   with exact equality iff `rho = sigma`.
3. Direct non-commuting `2 x 2` qubit witness, clean-crystal `H_PG v` (`Fin M x Fin 2`),
   `Even32` (`16` spinors), and `FCCBrillouin864` (`864` modes) instantiations.
4. Species-problem immunity via `N_sp`-sector additivity (`sum s : Fin N_sp` over decoupled sectors),
   honestly contrasted with single-particle `N_sp`-degenerate (`H = E • 1`) unsubtracted violation
   `bekensteinBound E R < vnEntropyMat rho` whenever `Real.exp (2 * pi * E * R) < N_sp`
   (including `Even32` `N_sp = 16` and `E8Root240` `N_sp = 240` at `E * R = 1/10`, while Casini
   subtraction gives `Delta S = 0`). -/
theorem Casini_QuantumRelativeEntropy_BekensteinBound_And_SpeciesContrast :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
        (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian),
      ρ.PosSemidef → ρ.trace = 1 → (∀ j : ι, 0 < hσ.eigenvalues j) → σ.trace = 1 →
      0 ≤ qRelEntropy ρ σ hρ hσ ∧ (qRelEntropy ρ σ hρ hσ = 0 ↔ ρ = σ)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (H ρ : Matrix ι ι ℂ) (R : ℝ)
        (hH : H.IsHermitian) (hρ : ρ.IsHermitian),
      ρ.PosSemidef → ρ.trace = 1 →
      let σ := gibbsMat H hH (2 * Real.pi * R)
      let hσ := gibbsMat_isHermitian H hH (2 * Real.pi * R)
      qRelEntropy ρ σ hρ hσ =
        2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) -
          (vnEntropyMat ρ hρ - vnEntropyMat σ hσ) ∧
      vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤
        2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) ∧
      (vnEntropyMat ρ hρ - vnEntropyMat σ hσ =
        2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) ↔ ρ = σ)) ∧
    (∀ R : ℝ,
      let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
      let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]
      ∃ (hH : H.IsHermitian) (hρ : ρ.IsHermitian),
        ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ * H ≠ H * ρ ∧
        vnEntropyMat ρ hρ - vnEntropyMat (gibbsMat H hH (2 * Real.pi * R))
            (gibbsMat_isHermitian H hH (2 * Real.pi * R)) ≤
          2 * Real.pi * R * ((ρ * H).trace.re -
            (gibbsMat H hH (2 * Real.pi * R) * H).trace.re)) ∧
    ((∀ (M : ℕ) (v : Fin (M + 1) → ℝ) (ρ : Matrix (Fin (M + 1) × Fin 2) (Fin (M + 1) × Fin 2) ℂ)
        (R : ℝ) (hρ : ρ.IsHermitian),
        ρ.PosSemidef → ρ.trace = 1 →
        ∃ hH : (H_PG v).IsHermitian,
          let σ := gibbsMat (H_PG v) hH (2 * Real.pi * R)
          let hσ := gibbsMat_isHermitian (H_PG v) hH (2 * Real.pi * R)
          vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤
            2 * Real.pi * R * ((ρ * H_PG v).trace.re - (σ * H_PG v).trace.re)) ∧
      (∀ (ω R : ℝ) (ρ : Matrix Even32 Even32 ℂ) (hρ : ρ.IsHermitian),
        ρ.PosSemidef → ρ.trace = 1 →
        let H_even : Matrix Even32 Even32 ℂ :=
          Matrix.diagonal fun e => ((ω * ((popcount5 e.1 : ℝ) - 5 / 2) : ℝ) : ℂ)
        ∃ hH : H_even.IsHermitian,
          let σ := gibbsMat H_even hH (2 * Real.pi * R)
          let hσ := gibbsMat_isHermitian H_even hH (2 * Real.pi * R)
          vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤
            2 * Real.pi * R * ((ρ * H_even).trace.re - (σ * H_even).trace.re)) ∧
      (∀ (R : ℝ) (ρ : Matrix FCCBrillouin864 FCCBrillouin864 ℂ) (hρ : ρ.IsHermitian),
        ρ.PosSemidef → ρ.trace = 1 →
        let H_fcc : Matrix FCCBrillouin864 FCCBrillouin864 ℂ :=
          Matrix.diagonal fun k => (omegaFCC_grid k : ℂ)
        ∃ hH : H_fcc.IsHermitian,
          let σ := gibbsMat H_fcc hH (2 * Real.pi * R)
          let hσ := gibbsMat_isHermitian H_fcc hH (2 * Real.pi * R)
          vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤
            2 * Real.pi * R * ((ρ * H_fcc).trace.re - (σ * H_fcc).trace.re))) ∧
    ((∀ (N_sp : ℕ) (ι : Fin N_sp → Type) [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
        [∀ s, Nonempty (ι s)] (H ρ : ∀ s, Matrix (ι s) (ι s) ℂ) (R : ℝ)
        (hH : ∀ s, (H s).IsHermitian) (hρ : ∀ s, (ρ s).IsHermitian),
        (∀ s, (ρ s).PosSemidef) → (∀ s, (ρ s).trace = 1) →
        ∑ s : Fin N_sp, (vnEntropyMat (ρ s) (hρ s) -
          vnEntropyMat (gibbsMat (H s) (hH s) (2 * Real.pi * R))
            (gibbsMat_isHermitian (H s) (hH s) (2 * Real.pi * R))) ≤
          2 * Real.pi * R * ∑ s : Fin N_sp, ((ρ s * H s).trace.re -
            (gibbsMat (H s) (hH s) (2 * Real.pi * R) * H s).trace.re)) ∧
      (∀ (N_sp : ℕ), 0 < N_sp → ∀ E R : ℝ, Real.exp (2 * Real.pi * E * R) < (N_sp : ℝ) →
        let H : Matrix (Fin N_sp) (Fin N_sp) ℂ := (E : ℂ) • 1
        let ρ : Matrix (Fin N_sp) (Fin N_sp) ℂ := ((1 / (N_sp : ℝ) : ℝ) : ℂ) • 1
        ∃ (hH : H.IsHermitian) (hρ : ρ.IsHermitian),
          ρ.PosSemidef ∧ ρ.trace = 1 ∧
          bekensteinBound E R < vnEntropyMat ρ hρ ∧
          vnEntropyMat ρ hρ - vnEntropyMat (gibbsMat H hH (2 * Real.pi * R))
            (gibbsMat_isHermitian H hH (2 * Real.pi * R)) = 0) ∧
      (bekensteinBound (1 / 10) 1 < Real.log (Fintype.card Even32 : ℝ) ∧
        bekensteinBound (1 / 10) 1 < Real.log (Fintype.card E8Root240 : ℝ))) := by
  refine ⟨fun ρ σ hρ hσ hρp hρt hσp hσt => klein_inequality_hermitian ρ σ hρ hσ hρp hρt hσp hσt,
    fun H ρ R hH hρ hρp hρt => ⟨casini_relEntropy_identity H ρ R hH hρ hρp hρt,
      casini_bekenstein_bound H ρ R hH hρ hρp hρt⟩,
    noncommuting_qubit_casini_witness,
    ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · intro M v ρ R hρ hρp hρt
    have hH : (H_PG v).IsHermitian := (UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 (M + 1) 0 v).1
    exact ⟨hH, (casini_bekenstein_bound (H_PG v) ρ R hH hρ hρp hρt).1⟩
  · intro ω R ρ hρ hρp hρt H_even
    have : Nonempty Even32 := ⟨⟨0, by decide⟩⟩
    have hH : H_even.IsHermitian :=
      Matrix.isHermitian_diagonal_iff.mpr fun _ =>
        by simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
    exact ⟨hH, (casini_bekenstein_bound H_even ρ R hH hρ hρp hρt).1⟩
  · intro R ρ hρ hρp hρt H_fcc
    have : Nonempty FCCBrillouin864 := ⟨(0, 0, 0)⟩
    have hH : H_fcc.IsHermitian :=
      Matrix.isHermitian_diagonal_iff.mpr fun _ =>
        by simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
    exact ⟨hH, (casini_bekenstein_bound H_fcc ρ R hH hρ hρp hρt).1⟩
  · intro N_sp ι _ _ _ H ρ R hH hρ hρp hρt
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ =>
      (casini_bekenstein_bound (H s) (ρ s) R (hH s) (hρ s) (hρp s) (hρt s)).1
  · intro N_sp hN E R hexp
    obtain ⟨hH, hρ, hρp, hρt, _, _, h0, hviol⟩ :=
      unsubtracted_species_violation_and_casini_immunity N_sp hN E R
    exact ⟨hH, hρ, hρp, hρt, hviol hexp, h0⟩
  · have heven_card : Fintype.card Even32 = 16 :=
      CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor.2.2.1.1
    have he8_card : Fintype.card E8Root240 = 240 := by
      have hZ := (CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.1.2.2
        0 0 0 0).2.2.1
      unfold Z_part at hZ
      simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hZ
      exact_mod_cast hZ
    have hbek : bekensteinBound (1 / 10) 1 < 1 := by
      unfold bekensteinBound
      linarith [Real.pi_lt_four]
    have hlog3 : 1 < Real.log 3 := by
      have h := Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
      rwa [Real.log_exp] at h
    have hlog16 : Real.log 3 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
    have hlog240 : Real.log 16 < Real.log 240 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [heven_card, he8_card]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩


/-! ## §2 Which Entropy Has a Second Law in Time? 4-Way Classification (`CRY-175`) -/

/-- Pointer-basis diagonal probability vector `p_i = Re(rho_{ii})`. -/
def diagProb {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) (i : ι) : ℝ :=
  (ρ i i).re

/-- Column-stochastic Markov transition matrix (`W i j >= 0`, `sum_i W i j = 1`). -/
def IsColStochastic {S : Type} [Fintype S] (W : Matrix S S ℝ) : Prop :=
  (∀ i j : S, 0 ≤ W i j) ∧ (∀ j : S, ∑ i : S, W i j = 1)

/-- Uniform `12`-neighbor random-walk transition matrix on `864`-site `FCC12`. -/
noncomputable def W_FCC12 : Matrix FCC12 FCC12 ℝ :=
  Matrix.of fun x y => ∑ e : Fin 12, if x = y + fccShiftVec e then (1 / 12 : ℝ) else 0

private lemma unitary_vnEntropyMat_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (U ρ : Matrix ι ι ℂ) (hUL : Uᴴ * U = 1) (_hUR : U * Uᴴ = 1) (hρ : ρ.IsHermitian) :
    let ρ' := U * ρ * Uᴴ
    ∃ hρ' : ρ'.IsHermitian,
      ρ'.trace = ρ.trace ∧
      vnEntropyMat ρ' hρ' = vnEntropyMat ρ hρ ∧
      (ρ.PosSemidef → ρ'.PosSemidef) := by
  intro ρ'
  have hρ' := hermitian_unitary_conj U ρ hρ
  have htr : ρ'.trace = ρ.trace := by
    dsimp only [ρ']
    rw [Matrix.trace_mul_cycle, hUL, Matrix.one_mul]
  have hchar : ρ'.charpoly = ρ.charpoly := by
    dsimp only [ρ']
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUL, Matrix.one_mul]
  have heig : hρ'.eigenvalues = hρ.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hρ' hρ).mpr hchar
  have hS : vnEntropyMat ρ' hρ' = vnEntropyMat ρ hρ := by
    unfold vnEntropyMat
    rw [heig]
  exact ⟨hρ', htr, hS, fun hpsd => hpsd.mul_mul_conjTranspose_same U⟩

private lemma diagonal_pinching_inequality {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    IsProbDist (diagProb ρ) ∧ vnEntropyMat ρ hρ ≤ shannonEntropy (diagProb ρ) := by
  let U : Matrix ι ι ℂ := (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
  let M : Matrix ι ι ℝ := Matrix.of fun i j => ‖U i j‖ ^ 2
  have hM : IsDoublyStochastic M :=
    unitary_doublyStochastic U (Unitary.coe_star_mul_self hρ.eigenvectorUnitary)
      (Unitary.coe_mul_star_self hρ.eigenvectorUnitary)
  have hspec := herm_spectral_mat_eq ρ hρ
  have hdiag_eq : diagProb ρ = M *ᵥ hρ.eigenvalues := by
    ext i
    have hii : ρ i i = ∑ j : ι, ((‖U i j‖ ^ 2 * hρ.eigenvalues j : ℝ) : ℂ) := by
      nth_rw 1 [hspec]
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change U i j * (hρ.eigenvalues j : ℂ) * star (U i j) = _
      rw [Complex.star_def]
      have h1 : U i j * (hρ.eigenvalues j : ℂ) * starRingEnd ℂ (U i j) =
          (starRingEnd ℂ (U i j) * U i j) * (hρ.eigenvalues j : ℂ) := by ring
      have hnorm : starRingEnd ℂ (U i j) * U i j = ((‖U i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [h1, hnorm, ← Complex.ofReal_mul]
    unfold diagProb
    rw [hii, Complex.re_sum]
    simp only [Complex.ofReal_re, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
  have hp_eig : IsProbDist hρ.eigenvalues := isProbDist_eigenvalues ρ hρ hρ_psd hρ_tr
  have h2nd :=
    CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.2.1.2.2.1.1
      hρ.eigenvalues M hp_eig hM
  rw [← hdiag_eq] at h2nd
  exact ⟨h2nd.1, h2nd.2⟩

private lemma cayley_M1_strict_entanglement_growth :
    let v0 : Fin 1 → ℝ := fun _ => 0
    let C0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
      Matrix.of fun p q => if p.2 = 0 ∧ q.2 = 0 then 1 else 0
    let e : (Fin 1 × Fin 2) ≃ Fin 1 ⊕ Fin 1 :=
      { toFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
        invFun := fun s => match s with | Sum.inl i => (i, 0) | Sum.inr j => (j, 1)
        left_inv := fun ⟨i, j⟩ => by rcases fin2_cases j with rfl | rfl <;> rfl
        right_inv := fun s => by rcases s with i | j <;> simp }
    let C1 := cayleyPGTrajectory 1 (fun _ => v0) C0 1
    let C0_ext := C0.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)
    let C1_ext := C1.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)
    ∃ (hC0 : C0.IsHermitian) (hC1 : C1.IsHermitian)
      (hE0 : C0_ext.IsHermitian) (hE1 : C1_ext.IsHermitian),
      peschelEntropy C0 hC0 = 0 ∧
      peschelEntropy C1 hC1 = 0 ∧
      peschelEntropy C0_ext hE0 = 0 ∧
      peschelEntropy C1_ext hE1 = binaryEntropy (16 / 25) ∧
      0 < peschelEntropy C1_ext hE1 := by
  intro v0 C0 e C1 C0_ext C1_ext
  have hC0 : C0.IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, C0, Matrix.of_apply]
    by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0 <;> simp [hp, hq]
  have hC02 : C0 * C0 = C0 := by
    ext p q
    simp only [C0, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two]
    rcases fin2_cases p.2 with hp | hp <;> rcases fin2_cases q.2 with hq | hq <;> simp [hp, hq]
  obtain ⟨hC0_mul, _, hS_tot0⟩ := peschel_unitary_evolution_invariants.1 C0 hC0 hC02
  obtain ⟨hC1, hC1_2, _, _, _, hS_tot1⟩ :=
    peschel_unitary_evolution_invariants.2.1 (U_Cayley 1 (H_PG v0)) C0
      (UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 1 1 v0).2.2.1
      (UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 1 1 v0).2.1 hC0 hC02
  let M_wit : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then (3 / 5 : ℂ) else -(4 / 5 : ℂ) * Complex.I
  have hH_pg := (UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 1 1 v0).1
  have hAp_unit : IsUnit (A_plus 1 (H_PG v0)).det :=
    (UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.1 1 (H_PG v0) hH_pg).1
  have hAp_mul : M_wit * A_plus 1 (H_PG v0) = A_minus 1 (H_PG v0) := by
    ext p q
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    fin_cases p1
    fin_cases q1
    rcases fin2_cases p2 with rfl | rfl <;> rcases fin2_cases q2 with rfl | rfl <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        M_wit, Matrix.of_apply, A_plus, A_minus, H_PG, hOnSitePG] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  have hU_eq : U_Cayley 1 (H_PG v0) = M_wit := by
    unfold U_Cayley
    calc A_minus 1 (H_PG v0) * (A_plus 1 (H_PG v0))⁻¹
        = (M_wit * A_plus 1 (H_PG v0)) * (A_plus 1 (H_PG v0))⁻¹ := by rw [hAp_mul]
      _ = M_wit * (A_plus 1 (H_PG v0) * (A_plus 1 (H_PG v0))⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M_wit := by rw [Matrix.mul_nonsing_inv _ hAp_unit, Matrix.mul_one]
  have hC1_eq : C1 = M_wit * C0 * M_witᴴ := by
    change U_Cayley 1 (H_PG v0) * C0 * (U_Cayley 1 (H_PG v0))ᴴ = _
    rw [hU_eq]
  have hC1_11 : C1 (0, 1) (0, 1) = (16 / 25 : ℂ) := by
    rw [hC1_eq]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      M_wit, C0, Matrix.of_apply, Matrix.conjTranspose_apply]
    simp
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  have hE0 : C0_ext.IsHermitian := by
    ext i j; simp [C0_ext, C0, e]
  have hE1 : C1_ext.IsHermitian := by
    ext i j
    simp only [C1_ext, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Function.comp_apply]
    exact congrFun (congrFun hC1.eq (e.symm (Sum.inr i))) (e.symm (Sum.inr j))
  have hE0_val : C0_ext = 0 := by
    ext i j; simp [C0_ext, C0, e]
  have hS_E0 : peschelEntropy C0_ext hE0 = 0 := by
    have he0 : ∀ i : Fin 1, hE0.eigenvalues i = 0 := by
      intro i
      have h0 : C0_ext *ᵥ ⇑(hE0.eigenvectorBasis i) = 0 :=
        (congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M *ᵥ ⇑(hE0.eigenvectorBasis i))
          hE0_val).trans (Matrix.zero_mulVec _)
      have hev := hE0.eigenvalues_eq i
      rw [h0, dotProduct_zero, map_zero] at hev
      exact hev
    unfold peschelEntropy
    simp [he0, binaryEntropy]
  have hE1_eig : hE1.eigenvalues 0 = 16 / 25 := by
    have htr := hermitian_trace_eq_sum_re C1_ext hE1
    rw [Fin.sum_univ_one] at htr
    have htrC : C1_ext.trace = (16 / 25 : ℂ) := by
      simp only [C1_ext, Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.submatrix_apply,
        Function.comp_apply, e]
      exact hC1_11
    rw [htrC] at htr
    norm_num at htr
    exact htr.symm
  have hS_E1 : peschelEntropy C1_ext hE1 = binaryEntropy (16 / 25) := by
    unfold peschelEntropy
    rw [Fin.sum_univ_one, hE1_eig]
  have hpos_E1 : 0 < peschelEntropy C1_ext hE1 := by
    rw [hS_E1]
    unfold binaryEntropy
    have h1 : Real.log (16 / 25 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h2 : Real.log (1 - (16 / 25 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
    nlinarith
  exact ⟨hC0, hC1, hE0, hE1, hS_tot0, hS_tot1, hS_E0, hS_E1, hpos_E1⟩

private lemma log_sum_inequality {J : Type} [Fintype J]
    (a b : J → ℝ) (ha : ∀ j : J, 0 ≤ a j) (hb : ∀ j : J, 0 ≤ b j)
    (hzero : ∀ j : J, b j = 0 → a j = 0) :
    (∑ j : J, a j) * Real.log ((∑ j : J, a j) / (∑ j : J, b j)) ≤
      ∑ j : J, a j * Real.log (a j / b j) := by
  let A : ℝ := ∑ j : J, a j
  let B : ℝ := ∑ j : J, b j
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ => ha j
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ => hb j
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · have hbj0 : ∀ j : J, b j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hb j')).mp hB0.symm j (Finset.mem_univ j)
    have haj0 : ∀ j : J, a j = 0 := fun j => hzero j (hbj0 j)
    simp only [haj0, zero_mul, Finset.sum_const_zero, zero_div, Real.log_zero, le_refl]
  · rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · have haj0 : ∀ j : J, a j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => ha j')).mp hA0.symm j (Finset.mem_univ j)
      simp only [haj0, zero_mul, Finset.sum_const_zero, zero_div, Real.log_zero, le_refl]
    · have hterm : ∀ j : J, a j - (A / B) * b j ≤
          a j * Real.log (a j / b j) - a j * Real.log (A / B) := by
        intro j
        rcases (hb j).eq_or_lt with hbj0 | hbj_pos
        · have haj0 : a j = 0 := hzero j hbj0.symm
          rw [haj0, ← hbj0]
          simp
        · rcases (ha j).eq_or_lt with haj0 | haj_pos
          · rw [← haj0]
            simp only [zero_sub, zero_div, Real.log_zero, zero_mul, sub_self, neg_nonpos]
            exact mul_nonneg (div_nonneg hA_pos.le hB_pos.le) hbj_pos.le
          · have hAB_pos : 0 < A / B := div_pos hA_pos hB_pos
            have hq_pos : 0 < a j / b j := div_pos haj_pos hbj_pos
            have hx_nn : 0 ≤ (a j / b j) / (A / B) := div_nonneg hq_pos.le hAB_pos.le
            have hineq := Real.self_sub_one_le_mul_log hx_nn
            have hfac_pos : 0 < (A / B) * b j := mul_pos hAB_pos hbj_pos
            have hmul := mul_le_mul_of_nonneg_left hineq hfac_pos.le
            have hL : (A / B) * b j * ((a j / b j) / (A / B) - 1) = a j - (A / B) * b j := by
              field_simp [hB_pos.ne', hA_pos.ne', hbj_pos.ne']
            have hR : (A / B) * b j * ((a j / b j) / (A / B) * Real.log ((a j / b j) / (A / B))) =
                a j * Real.log (a j / b j) - a j * Real.log (A / B) := by
              rw [Real.log_div hq_pos.ne' hAB_pos.ne']
              field_simp [hB_pos.ne', hA_pos.ne', hbj_pos.ne']
            rw [hL, hR] at hmul
            exact hmul
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      have hL_sum : (∑ j : J, (a j - (A / B) * b j)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        change A - (A / B) * B = 0
        rw [div_mul_cancel₀ _ hB_pos.ne', sub_self]
      have hR_sum : (∑ j : J, (a j * Real.log (a j / b j) - a j * Real.log (A / B))) =
          (∑ j : J, a j * Real.log (a j / b j)) - A * Real.log (A / B) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hL_sum, hR_sum] at hsum
      linarith

private lemma colStochastic_preserves_prob {S : Type} [Fintype S]
    (W : Matrix S S ℝ) (hW : IsColStochastic W) (p : S → ℝ) (hp : IsProbDist p) :
    IsProbDist (W *ᵥ p) := by
  refine ⟨fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hW.1 i j) (hp.1 j), ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  have hcol : ∀ j : S, (∑ i : S, W i j * p j) = p j := fun j => by
    rw [← Finset.sum_mul, hW.2 j, one_mul]
  simp_rw [hcol]
  exact hp.2

private lemma discrete_dpi_klDiv {S : Type} [Fintype S]
    (W : Matrix S S ℝ) (hW : IsColStochastic W) (p q : S → ℝ)
    (hp : IsProbDist p) (_hq : IsProbDist q) (hq_pos : ∀ s : S, 0 < q s) :
    klDiv (W *ᵥ p) (W *ᵥ q) ≤ klDiv p q := by
  have hrow : ∀ i : S,
      (W *ᵥ p) i * Real.log ((W *ᵥ p) i / (W *ᵥ q) i) ≤
        ∑ j : S, W i j * (p j * Real.log (p j / q j)) := by
    intro i
    have hls := log_sum_inequality (fun j => W i j * p j) (fun j => W i j * q j)
      (fun j => mul_nonneg (hW.1 i j) (hp.1 j))
      (fun j => mul_nonneg (hW.1 i j) (hq_pos j).le)
      (fun j hj => by
        rcases mul_eq_zero.mp hj with hW0 | hq0
        · rw [hW0, zero_mul]
        · exact absurd hq0 (hq_pos j).ne')
    refine hls.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (hW.1 i j).eq_or_lt with hW0 | hW_pos
    · rw [← hW0]; simp
    · rw [mul_div_mul_left _ _ hW_pos.ne']
      ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  have hrhs : (∑ i : S, ∑ j : S, W i j * (p j * Real.log (p j / q j))) = klDiv p q := by
    rw [Finset.sum_comm]
    unfold klDiv
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hW.2 j, one_mul]
  rw [hrhs] at hsum
  exact hsum

private lemma discrete_spohn_second_law {S : Type} [Fintype S] [Nonempty S]
    (W : Matrix S S ℝ) (E p : S → ℝ) (β : ℝ)
    (hW : IsColStochastic W) (hstat : W *ᵥ gibbsDist E β = gibbsDist E β) (hp : IsProbDist p) :
    IsProbDist (W *ᵥ p) ∧
    0 ≤ klDiv p (gibbsDist E β) - klDiv (W *ᵥ p) (gibbsDist E β) ∧
    klDiv p (gibbsDist E β) - klDiv (W *ᵥ p) (gibbsDist E β) =
      (shannonEntropy (W *ᵥ p) - shannonEntropy p) -
        β * (meanEnergy (W *ᵥ p) E - meanEnergy p E) := by
  obtain ⟨hgP, hg_pos⟩ := gibbsDist_isProbDist_loc E β
  have hp' := colStochastic_preserves_prob W hW p hp
  have hdpi := discrete_dpi_klDiv W hW p (gibbsDist E β) hp hgP hg_pos
  rw [hstat] at hdpi
  have hc1 := ((CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.2.1.2.1
    p p E E β).2.2 hp).1
  have hc2 := ((CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.2.1.2.1
    p (W *ᵥ p) E E β).2.2 hp').1
  refine ⟨hp', sub_nonneg.mpr hdpi, ?_⟩
  rw [← hc1, ← hc2]
  ring

private lemma fccShiftVec_inj_loc : Function.Injective fccShiftVec := by
  intro a b h
  have h1 : fccShifts12 a = fccShifts12 b := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h1 (by decide)

private lemma fccShiftVec_opp_loc (e : Fin 12) :
    fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i
  fin_cases e <;> fin_cases i <;> decide

private lemma W_FCC12_props :
    IsDoublyStochastic W_FCC12 ∧
    IsColStochastic W_FCC12 ∧
    (∀ x y : FCC12, W_FCC12 x y = W_FCC12 y x) ∧
    (∀ x y : FCC12,
      W_FCC12 x y = if (x - y) ∈ (Finset.univ.image fccShiftVec) then (1 / 12 : ℝ) else 0) ∧
    (W_FCC12 *ᵥ (fun _ : FCC12 => (1 / 864 : ℝ)) = fun _ : FCC12 => (1 / 864 : ℝ)) := by
  have hnn : ∀ x y : FCC12, 0 ≤ W_FCC12 x y := fun x y => by
    simp only [W_FCC12, Matrix.of_apply]
    exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
  have hrow : ∀ x : FCC12, ∑ y : FCC12, W_FCC12 x y = 1 := by
    intro x
    unfold W_FCC12
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    have hpt : ∀ e : Fin 12, (∑ y : FCC12, if x = y + fccShiftVec e then (1 / 12 : ℝ) else 0) =
        1 / 12 := by
      intro e
      rw [Finset.sum_eq_single (x - fccShiftVec e)]
      · simp only [sub_add_cancel, ↓reduceIte]
      · intro y _ hy
        have hne : x ≠ y + fccShiftVec e := fun h => hy (by rw [h]; simp)
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hcol : ∀ y : FCC12, ∑ x : FCC12, W_FCC12 x y = 1 := by
    intro y
    unfold W_FCC12
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    have hpt : ∀ e : Fin 12, (∑ x : FCC12, if x = y + fccShiftVec e then (1 / 12 : ℝ) else 0) =
        1 / 12 := by
      intro e
      rw [Finset.sum_eq_single (y + fccShiftVec e)]
      · simp only [↓reduceIte]
      · intro x _ hx; simp only [hx, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsymm : ∀ x y : FCC12, W_FCC12 x y = W_FCC12 y x := by
    intro x y
    let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12,
      fun e => by fin_cases e <;> rfl, fun e => by fin_cases e <;> rfl⟩
    unfold W_FCC12
    simp only [Matrix.of_apply]
    rw [← Equiv.sum_comp eOpp (fun e => if x = y + fccShiftVec e then (1 / 12 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [eOpp, Equiv.coe_fn_mk, fccShiftVec_opp_loc]
    have hiff : x = y + -fccShiftVec e ↔ y = x + fccShiftVec e := by
      constructor <;> intro h
      · rw [h]; simp
      · rw [h]; simp
    simp only [hiff]
  have hite : ∀ x y : FCC12,
      W_FCC12 x y = if (x - y) ∈ (Finset.univ.image fccShiftVec) then (1 / 12 : ℝ) else 0 := by
    intro x y
    unfold W_FCC12
    simp only [Matrix.of_apply]
    by_cases hmem : (x - y) ∈ Finset.univ.image fccShiftVec
    · simp only [hmem, ↓reduceIte]
      rcases Finset.mem_image.mp hmem with ⟨e₀, _, he₀⟩
      rw [Finset.sum_eq_single e₀]
      · have hxe₀ : x = y + fccShiftVec e₀ := by rw [he₀]; simp
        simp only [hxe₀, ↓reduceIte]
      · intro e _ he
        have hne : x ≠ y + fccShiftVec e := fun h => by
          apply he
          exact fccShiftVec_inj_loc (by rw [he₀, h]; simp)
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hne : x ≠ y + fccShiftVec e := fun h => by
        apply hmem
        exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, by rw [h]; simp⟩
      simp only [hne, ↓reduceIte]
  have hstat : W_FCC12 *ᵥ (fun _ : FCC12 => (1 / 864 : ℝ)) = fun _ : FCC12 => (1 / 864 : ℝ) := by
    ext x
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow x, one_mul]
  exact ⟨⟨hnn, hrow, hcol⟩, ⟨hnn, hcol⟩, hsymm, hite, hstat⟩

private lemma e8_turn_30_loc : ∀ v : Fin 8 → ℤ, Turn.turn^[30] v = v :=
  RecurrenceAndLoschmidt_E8E9E10_Dichotomy.2.2.1.1

/-- **Headline Theorem 2 (`SecondLawInTime_UnitaryInvariance_Pinching_DPI_Spohn_And_FCC12`, `CRY-175`, `shape, not a result`):**
Four-way classification of which entropy obeys a second law in time:
1. **Part 2A (Fine-grained `vnEntropyMat`: NO strict second law):** strictly constant under ALL
   unitary evolutions `U * rho * Uᴴ` (and specifically under `U_Cayley dt (H_PG v)`).
2. **Part 2B (Coarse-grained diagonal `shannonEntropy (diagProb rho)`: pinching & recurrence):**
   satisfies `vnEntropyMat rho <= shannonEntropy (diagProb rho)` for every density matrix, while
   finite-order unitary dynamics (`U^N = 1`) and finite bijections (`poincare_finite_injective_returns`,
   `Turn.turn^[30] = id`) exhibit Poincare return rather than perpetual strict increase.
3. **Part 2C (Subsystem entanglement from product states: scrambling growth):** under
   `cayleyPGTrajectory dt v C0 k`, total `peschelEntropy Ck = 0`, `S_int = S_ext`, any initially
   block-diagonal `C0` starts at `S_ext(0) = 0 <= S_ext(k)`, and `M = 1` `U_Cayley 1 (H_PG 0)`
   exhibits strict growth `0 < binaryEntropy (16 / 25)`.
4. **Part 2D (Stochastic/CPTP channels: TRUE monotonic second law):** log-sum inequality, discrete
   DPI `klDiv (W *ᵥ p) (W *ᵥ q) <= klDiv p q` for all column-stochastic `W`, Spohn non-negative
   entropy production `0 <= klDiv p pi - klDiv (W *ᵥ p) pi = (S(W p) - S(p)) - beta (E(W p) - E(p))`,
   doubly-stochastic H-theorem, and direct instantiation on `864`-site `FCC12` `W_FCC12`. -/
theorem SecondLawInTime_UnitaryInvariance_Pinching_DPI_Spohn_And_FCC12 :
    ((∀ {ι : Type} [Fintype ι] [DecidableEq ι] (U ρ : Matrix ι ι ℂ),
        Uᴴ * U = 1 → U * Uᴴ = 1 → (hρ : ρ.IsHermitian) →
        ∃ hρ' : (U * ρ * Uᴴ).IsHermitian,
          (U * ρ * Uᴴ).trace = ρ.trace ∧
          vnEntropyMat (U * ρ * Uᴴ) hρ' = vnEntropyMat ρ hρ ∧
          (ρ.PosSemidef → (U * ρ * Uᴴ).PosSemidef)) ∧
      (∀ (M : ℕ) (dt : ℝ) (v : Fin M → ℝ) (ρ : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℂ)
          (hρ : ρ.IsHermitian),
        let U := U_Cayley dt (H_PG v)
        ∃ hρ' : (U * ρ * Uᴴ).IsHermitian,
          vnEntropyMat (U * ρ * Uᴴ) hρ' = vnEntropyMat ρ hρ)) ∧
    ((∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian),
        ρ.PosSemidef → ρ.trace = 1 →
        IsProbDist (diagProb ρ) ∧ vnEntropyMat ρ hρ ≤ shannonEntropy (diagProb ρ)) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (U ρ₀ : Matrix ι ι ℂ) (N : ℕ),
        U ^ N = 1 → diagProb (U ^ N * ρ₀ * (U ^ N)ᴴ) = diagProb ρ₀) ∧
      (∀ {α : Type} [Fintype α] (f : α → α), Function.Injective f →
        ∀ x : α, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) ∧
      (∀ v : Fin 8 → ℤ, Turn.turn^[30] v = v)) ∧
    ((∀ (M : ℕ) (dt : ℝ) (v : ℕ → Fin M → ℝ) (C0 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℂ)
        {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (e : (Fin M × Fin 2) ≃ α ⊕ β),
        C0.IsHermitian → C0 * C0 = C0 →
        (C0.submatrix (e.symm ∘ Sum.inl) (e.symm ∘ Sum.inr) = 0) →
        ∀ k : ℕ,
          let Ck := cayleyPGTrajectory dt v C0 k
          let Ck_int := Ck.submatrix (e.symm ∘ Sum.inl) (e.symm ∘ Sum.inl)
          let Ck_ext := Ck.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)
          let C0_ext := C0.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)
          ∃ (hCk : Ck.IsHermitian) (hIk : Ck_int.IsHermitian)
            (hEk : Ck_ext.IsHermitian) (hE0 : C0_ext.IsHermitian),
            peschelEntropy Ck hCk = 0 ∧
            peschelEntropy Ck_int hIk = peschelEntropy Ck_ext hEk ∧
            peschelEntropy C0_ext hE0 = 0 ∧
            peschelEntropy C0_ext hE0 ≤ peschelEntropy Ck_ext hEk ∧
            peschelEntropy Ck_ext hEk ≤ (min (Fintype.card α) (Fintype.card β) : ℝ) * Real.log 2) ∧
      (let v0 : Fin 1 → ℝ := fun _ => 0
       let C0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
         Matrix.of fun p q => if p.2 = 0 ∧ q.2 = 0 then 1 else 0
       let C1 := cayleyPGTrajectory 1 (fun _ => v0) C0 1
       let C1_ext : Matrix (Fin 1) (Fin 1) ℂ := C1.submatrix (fun i => (i, 1)) (fun i => (i, 1))
       ∃ (hC0 : C0.IsHermitian) (hC1 : C1.IsHermitian) (hE1 : C1_ext.IsHermitian),
         peschelEntropy C0 hC0 = 0 ∧
         peschelEntropy C1 hC1 = 0 ∧
         peschelEntropy C1_ext hE1 = binaryEntropy (16 / 25) ∧
         0 < peschelEntropy C1_ext hE1)) ∧
    ((∀ {J : Type} [Fintype J] (a b : J → ℝ),
        (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ b j) → (∀ j, b j = 0 → a j = 0) →
        (∑ j : J, a j) * Real.log ((∑ j : J, a j) / (∑ j : J, b j)) ≤
          ∑ j : J, a j * Real.log (a j / b j)) ∧
      (∀ {S : Type} [Fintype S] (W : Matrix S S ℝ) (p q : S → ℝ),
        IsColStochastic W → IsProbDist p → IsProbDist q → (∀ s, 0 < q s) →
        IsProbDist (W *ᵥ p) ∧ IsProbDist (W *ᵥ q) ∧ klDiv (W *ᵥ p) (W *ᵥ q) ≤ klDiv p q) ∧
      (∀ {S : Type} [Fintype S] [Nonempty S] (W : Matrix S S ℝ) (E p : S → ℝ) (β : ℝ),
        IsColStochastic W → W *ᵥ gibbsDist E β = gibbsDist E β → IsProbDist p →
        IsProbDist (W *ᵥ p) ∧
        0 ≤ klDiv p (gibbsDist E β) - klDiv (W *ᵥ p) (gibbsDist E β) ∧
        klDiv p (gibbsDist E β) - klDiv (W *ᵥ p) (gibbsDist E β) =
          (shannonEntropy (W *ᵥ p) - shannonEntropy p) -
            β * (meanEnergy (W *ᵥ p) E - meanEnergy p E)) ∧
      (∀ {S : Type} [Fintype S] (W : Matrix S S ℝ) (p : S → ℝ),
        IsDoublyStochastic W → IsProbDist p →
        IsProbDist (W *ᵥ p) ∧ shannonEntropy p ≤ shannonEntropy (W *ᵥ p)) ∧
      (IsDoublyStochastic W_FCC12 ∧ IsColStochastic W_FCC12 ∧
        (∀ x y : FCC12,
          W_FCC12 x y = if (x - y) ∈ (Finset.univ.image fccShiftVec) then (1 / 12 : ℝ) else 0) ∧
        (∀ p : FCC12 → ℝ, IsProbDist p →
          IsProbDist (W_FCC12 *ᵥ p) ∧ shannonEntropy p ≤ shannonEntropy (W_FCC12 *ᵥ p)) ∧
        (∀ p q : FCC12 → ℝ, IsProbDist p → IsProbDist q → (∀ x, 0 < q x) →
          klDiv (W_FCC12 *ᵥ p) (W_FCC12 *ᵥ q) ≤ klDiv p q))) := by
  refine ⟨⟨unitary_vnEntropyMat_eq, ?_⟩,
    ⟨diagonal_pinching_inequality, ?_, poincare_finite_injective_returns, e8_turn_30_loc⟩,
    ⟨?_, ?_⟩,
    ⟨log_sum_inequality, ?_, discrete_spohn_second_law, ?_, ?_⟩⟩
  · intro M dt v ρ hρ U
    have hU := (UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 M dt v).2
    obtain ⟨hρ', _, hS, _⟩ := unitary_vnEntropyMat_eq U ρ hU.2.1 hU.1 hρ
    exact ⟨hρ', hS⟩
  · intro ι _ _ U ρ₀ N hUN
    rw [hUN, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · intro M dt v C0 α β _ _ _ _ e hC0 hC02 hC0_off k Ck Ck_int Ck_ext C0_ext
    obtain ⟨hCk, hCk2, _, _, hSk⟩ := peschel_unitary_evolution_invariants.2.2 M dt v C0 hC0 hC02 k
    obtain ⟨hIk, hEk, hEqk, hNnk, hMaxk⟩ := page_curve_block_duality.2 e Ck hCk hCk2
    have hC0'_h : (C0.submatrix e.symm e.symm).IsHermitian := by
      ext x y
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hC0.eq (e.symm x)) (e.symm y)
    have hC0'_2 : (C0.submatrix e.symm e.symm) * (C0.submatrix e.symm e.symm) =
        C0.submatrix e.symm e.symm := by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [e.symm.sum_comp (fun z => C0 (e.symm x) z * C0 z (e.symm y))]
      simpa [Matrix.mul_apply] using congrFun (congrFun hC02 (e.symm x)) (e.symm y)
    obtain ⟨_, hE0_b, _, _, hBB_sub, _, _, _, _, _, hS0_eq, _, _⟩ :=
      page_curve_block_duality.1 (C0.submatrix e.symm e.symm) hC0'_h hC0'_2
    have hAB0 : projBlockAB (C0.submatrix e.symm e.symm) = 0 := by
      ext i j; exact congrFun (congrFun hC0_off i) j
    rw [hAB0, Matrix.conjTranspose_zero, Matrix.mul_zero] at hBB_sub
    have hBB_idem : projBlockBB (C0.submatrix e.symm e.symm) *
        projBlockBB (C0.submatrix e.symm e.symm) = projBlockBB (C0.submatrix e.symm e.symm) := by
      rw [Matrix.mul_sub, Matrix.mul_one] at hBB_sub
      exact (sub_eq_zero.mp hBB_sub).symm
    have hS_E0_b : peschelEntropy (projBlockBB (C0.submatrix e.symm e.symm)) hE0_b = 0 :=
      (peschel_unitary_evolution_invariants.1 _ hE0_b hBB_idem).2.2
    have hE0_eq : projBlockBB (C0.submatrix e.symm e.symm) = C0_ext := by ext i j; rfl
    have hE0 : C0_ext.IsHermitian := hE0_eq ▸ hE0_b
    have hS_E0 : peschelEntropy C0_ext hE0 = 0 := by
      rw [← peschelEntropy_congr_loc hE0_eq hE0_b hE0]; exact hS_E0_b
    exact ⟨hCk, hIk, hEk, hE0, hSk, hEqk, hS_E0, hS_E0.symm ▸ hNnk, hMaxk⟩
  · obtain ⟨hC0, hC1, _, hE1, hS0, hS1, _, hSE1_val, hSE1_pos⟩ := cayley_M1_strict_entanglement_growth
    exact ⟨hC0, hC1, hE1, hS0, hS1, hSE1_val, hSE1_pos⟩
  · intro S _ W p q hW hp hq hq_pos
    exact ⟨colStochastic_preserves_prob W hW p hp,
      colStochastic_preserves_prob W hW q hq,
      discrete_dpi_klDiv W hW p q hp hq hq_pos⟩
  · intro S _ W p hW hp
    exact CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.2.1.2.2.1.1
      p W hp hW
  · obtain ⟨hds, hcs, _, hite, _⟩ := W_FCC12_props
    refine ⟨hds, hcs, hite, fun p hp => ?_, fun p q hp hq hq_pos => ?_⟩
    · exact CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.2.1.2.2.1.1
        p W_FCC12 hp hds
    · exact discrete_dpi_klDiv W_FCC12 hcs p q hp hq hq_pos


/-! ## §3 The Holographic Bound on Clean Crystal: All 3 Counts (`CRY-178`) -/

/-- Even-parity integer `FCC` cube `{(x, y, z) in [-R, R]^3 : (x + y + z) mod 2 = 0}`. -/
def fccBox (R : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  (I ×ˢ (I ×ˢ I)).filter fun p => (p.1 + p.2.1 + p.2.2) % 2 = 0

/-- The `12` integer `FCC` nearest-neighbor shift vectors `(+-1, +-1, 0), (+-1, 0, +-1), (0, +-1, +-1)`. -/
def fccUnitShifts : Finset (ℤ × ℤ × ℤ) :=
  {(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
   (-1, -1, 0), (-1, 1, 0), (-1, 0, -1), (-1, 0, 1), (0, -1, -1), (0, -1, 1)}

/-- Exact count of directed `FCC` nearest-neighbor links exiting `fccBox R`. -/
def fccBoxCutLinks (R : ℕ) : ℕ :=
  ((fccBox R ×ˢ fccUnitShifts).filter fun ps =>
    (ps.1.1 + ps.2.1, ps.1.2.1 + ps.2.2.1, ps.1.2.2 + ps.2.2.2) ∉ fccBox R).card

/-- Continuum 3D Stefan-Boltzmann radiation energy density `u_rad(T) = (pi^2 / 15) * T^4`. -/
noncomputable def uRadSB (T : ℝ) : ℝ :=
  (Real.pi ^ 2 / 15) * T ^ 4

/-- Continuum 3D Stefan-Boltzmann radiation entropy density `s_rad(T) = (4/3) (pi^2 / 15) * T^3`. -/
noncomputable def sRadSB (T : ℝ) : ℝ :=
  (4 / 3 : ℝ) * (Real.pi ^ 2 / 15) * T ^ 3

/-- Euclidean 3-ball volume `V(R) = (4/3) * pi * R^3`. -/
noncomputable def V_sphere (R : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * R ^ 3

/-- Total thermal radiation energy `E_rad(R, T) = uRadSB(T) * V_sphere(R)`. -/
noncomputable def E_rad (R T : ℝ) : ℝ :=
  uRadSB T * V_sphere R

/-- Total thermal radiation entropy `S_rad(R, T) = sRadSB(T) * V_sphere(R)`. -/
noncomputable def S_rad (R T : ℝ) : ℝ :=
  sRadSB T * V_sphere R

/-- Directed boundary cut edges `(u, v)` with `u in A`, `v not in A`, and `adj u v`. -/
def graphEdgeCut {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (A : Finset V) : Finset (V × V) :=
  Finset.univ.filter fun e : V × V => e.1 ∈ A ∧ e.2 ∉ A ∧ adj e.1 e.2

private lemma fccBox_card_ge (R : ℕ) : 4 * R ^ 3 ≤ (fccBox R).card := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · let I2 : Finset ℤ := Finset.Ico (-(R : ℤ)) (R : ℤ)
    let D : Finset (ℤ × ℤ × ℕ) := I2 ×ˢ (I2 ×ˢ Finset.range R)
    let φ : ℤ × ℤ × ℕ → ℤ × ℤ × ℤ := fun q =>
      (q.1, q.2.1, -(R : ℤ) + 2 * (q.2.2 : ℤ) + (if (q.1 + q.2.1 - (R : ℤ)) % 2 = 0 then 0 else 1))
    have hI2_card : I2.card = 2 * R := by
      dsimp only [I2]
      rw [Int.card_Ico]
      omega
    have hD_card : D.card = 4 * R ^ 3 := by
      dsimp only [D]
      rw [Finset.card_product, Finset.card_product, hI2_card, Finset.card_range]
      ring
    have hmem : ∀ q ∈ D, φ q ∈ fccBox R := by
      rintro ⟨x, y, k⟩ hq
      simp only [D, I2, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hq
      rcases hq with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hk⟩
      simp only [fccBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, φ]
      refine ⟨⟨⟨hx1, hx2.le⟩, ⟨hy1, hy2.le⟩, ?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega
    have hinj : Function.Injective φ := by
      rintro ⟨x₁, y₁, k₁⟩ ⟨x₂, y₂, k₂⟩ h
      simp only [φ, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, hz⟩
      have hk : k₁ = k₂ := by omega
      subst hk; rfl
    have hcard_le : (D.image φ).card ≤ (fccBox R).card :=
      Finset.card_le_card fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact hmem q hq
    rw [Finset.card_image_of_injective D hinj, hD_card] at hcard_le
    exact hcard_le

private lemma fccUnitShifts_props :
    fccUnitShifts.card = 12 ∧
    (∀ s ∈ fccUnitShifts,
      (s.1 + s.2.1 + s.2.2) % 2 = 0 ∧
      -1 ≤ s.1 ∧ s.1 ≤ 1 ∧ -1 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧ -1 ≤ s.2.2 ∧ s.2.2 ≤ 1) := by
  decide

private lemma fccBoxCutLinks_le (R : ℕ) :
    fccBoxCutLinks R ≤ 72 * (2 * R + 1) ^ 2 := by
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hI_card : I.card = 2 * R + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  let F1 : Finset (ℤ × ℤ × ℤ) := {-(R : ℤ)} ×ˢ (I ×ˢ I)
  let F2 : Finset (ℤ × ℤ × ℤ) := {(R : ℤ)} ×ˢ (I ×ˢ I)
  let F3 : Finset (ℤ × ℤ × ℤ) := I ×ˢ ({-(R : ℤ)} ×ˢ I)
  let F4 : Finset (ℤ × ℤ × ℤ) := I ×ˢ ({(R : ℤ)} ×ˢ I)
  let F5 : Finset (ℤ × ℤ × ℤ) := I ×ˢ (I ×ˢ {-(R : ℤ)})
  let F6 : Finset (ℤ × ℤ × ℤ) := I ×ˢ (I ×ˢ {(R : ℤ)})
  let Bnd : Finset (ℤ × ℤ × ℤ) := F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6
  have hF1 : F1.card = (2 * R + 1) ^ 2 := by simp [F1, hI_card, sq]
  have hF2 : F2.card = (2 * R + 1) ^ 2 := by simp [F2, hI_card, sq]
  have hF3 : F3.card = (2 * R + 1) ^ 2 := by simp [F3, hI_card, sq]
  have hF4 : F4.card = (2 * R + 1) ^ 2 := by simp [F4, hI_card, sq]
  have hF5 : F5.card = (2 * R + 1) ^ 2 := by simp [F5, hI_card, sq]
  have hF6 : F6.card = (2 * R + 1) ^ 2 := by simp [F6, hI_card, sq]
  have hBnd_card : Bnd.card ≤ 6 * (2 * R + 1) ^ 2 := by
    have h12 := Finset.card_union_le F1 F2
    have h13 := Finset.card_union_le (F1 ∪ F2) F3
    have h14 := Finset.card_union_le (F1 ∪ F2 ∪ F3) F4
    have h15 := Finset.card_union_le (F1 ∪ F2 ∪ F3 ∪ F4) F5
    have h16 := Finset.card_union_le (F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5) F6
    dsimp only [Bnd]
    omega
  have hsub : ((fccBox R ×ˢ fccUnitShifts).filter fun ps =>
      (ps.1.1 + ps.2.1, ps.1.2.1 + ps.2.2.1, ps.1.2.2 + ps.2.2.2) ∉ fccBox R) ⊆
      Bnd ×ˢ fccUnitShifts := by
    rintro ⟨⟨x, y, z⟩, ⟨sx, sy, sz⟩⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product, fccBox, Finset.mem_Icc] at hmem
    rcases hmem with ⟨⟨⟨⟨hx, hy, hz⟩, hpar_p⟩, hs_mem⟩, hout⟩
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    rcases hz with ⟨hz1, hz2⟩
    obtain ⟨hpar_s, hsx1, hsx2, hsy1, hsy2, hsz1, hsz2⟩ := fccUnitShifts_props.2 (sx, sy, sz) hs_mem
    have hpar_sum : ((x + sx) + (y + sy) + (z + sz)) % 2 = 0 := by
      have hre : (x + sx) + (y + sy) + (z + sz) = (x + y + z) + (sx + sy + sz) := by ring
      rw [hre, Int.add_emod, hpar_p, hpar_s]
      norm_num
    have hnot_box : ¬ ((-(R : ℤ) ≤ x + sx ∧ x + sx ≤ (R : ℤ)) ∧
        (-(R : ℤ) ≤ y + sy ∧ y + sy ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ z + sz ∧ z + sz ≤ (R : ℤ))) := by
      intro hbox
      apply hout
      exact ⟨hbox, hpar_sum⟩
    have hbdry : x = -(R : ℤ) ∨ x = (R : ℤ) ∨ y = -(R : ℤ) ∨ y = (R : ℤ) ∨
        z = -(R : ℤ) ∨ z = (R : ℤ) := by
      by_contra hnb
      apply hnot_box
      clear hpar_p hpar_s hpar_sum hout
      dsimp only at *
      omega
    refine Finset.mem_product.mpr ⟨?_, hs_mem⟩
    simp only [Bnd, F1, F2, F3, F4, F5, F6, I, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_Icc]
    rcases hbdry with rfl | rfl | rfl | rfl | rfl | rfl
    · left; left; left; left; left; exact ⟨rfl, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    · left; left; left; left; right; exact ⟨rfl, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    · left; left; left; right; exact ⟨⟨hx1, hx2⟩, rfl, ⟨hz1, hz2⟩⟩
    · left; left; right; exact ⟨⟨hx1, hx2⟩, rfl, ⟨hz1, hz2⟩⟩
    · left; right; exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, rfl⟩
    · right; exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, rfl⟩
  calc fccBoxCutLinks R
      ≤ (Bnd ×ˢ fccUnitShifts).card := Finset.card_le_card hsub
    _ = Bnd.card * fccUnitShifts.card := Finset.card_product _ _
    _ ≤ (6 * (2 * R + 1) ^ 2) * 12 := by
        rw [fccUnitShifts_props.1]
        exact Nat.mul_le_mul_right 12 hBnd_card
    _ = 72 * (2 * R + 1) ^ 2 := by ring

private lemma fccBox_volume_beats_area (R : ℕ) (hR : 73 ≤ R) :
    fccBoxCutLinks R < (fccBox R).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hR
  have hpoly : 4 * (k + 73) ^ 3 =
      72 * (2 * (k + 73) + 1) ^ 2 + (4 * k ^ 3 + 588 * k ^ 2 + 21612 * k + 220) := by
    ring
  have hlt : 72 * (2 * (k + 73) + 1) ^ 2 < 4 * (k + 73) ^ 3 := by omega
  have h1 := fccBoxCutLinks_le (k + 73)
  have h2 := fccBox_card_ge (k + 73)
  omega

private lemma casini_collapse_holographic_ceiling {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H ρ : Matrix ι ι ℂ) (G R : ℝ)
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1)
    (hG : 0 < G) (hR : 0 < R) :
    let σ := gibbsMat H hH (2 * Real.pi * R)
    let hσ := gibbsMat_isHermitian H hH (2 * Real.pi * R)
    let ΔE := (ρ * H).trace.re - (σ * H).trace.re
    (2 * G * ΔE ≤ R →
      vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤ (4 * Real.pi * R ^ 2) / (4 * G) ∧
      (4 * Real.pi * R ^ 2) / (4 * G) = Real.pi * R ^ 2 / G) := by
  intro σ hσ ΔE hcol
  have hcas := (casini_bekenstein_bound H ρ R hH hρ hρ_psd hρ_tr).1
  have hE_le : ΔE ≤ R / (2 * G) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hpiR : 0 ≤ 2 * Real.pi * R := by positivity
  have hmul := mul_le_mul_of_nonneg_left hE_le hpiR
  have harea : 2 * Real.pi * R * (R / (2 * G)) = (4 * Real.pi * R ^ 2) / (4 * G) := by
    field_simp [hG.ne']
  have harea2 : (4 * Real.pi * R ^ 2) / (4 * G) = Real.pi * R ^ 2 / G := by
    field_simp [hG.ne']
  exact ⟨by linarith, harea2⟩

private lemma rad_thooft_area_three_quarters (G R T : ℝ)
    (hG : 0 < G) (hR : 0 < R) (hT : 0 ≤ T) :
    S_rad R T ^ 4 = (256 / 81 : ℝ) * (Real.pi ^ 2 / 15) * V_sphere R * (E_rad R T) ^ 3 ∧
    (2 * G * E_rad R T ≤ R →
      S_rad R T ^ 4 ≤ (128 * Real.pi ^ 3 / (3645 * G ^ 3)) * R ^ 6 ∧
      (S_rad R T / (Real.pi * R ^ 2 / G)) ^ 4 ≤ (128 / 3645 : ℝ) * (G / (Real.pi * R ^ 2)) ∧
      ∀ ε : ℝ, 0 < ε → (128 * G / (3645 * Real.pi * ε ^ 4)) ≤ R ^ 2 →
        S_rad R T ≤ ε * (Real.pi * R ^ 2 / G)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hid : S_rad R T ^ 4 =
      (256 / 81 : ℝ) * (Real.pi ^ 2 / 15) * V_sphere R * (E_rad R T) ^ 3 := by
    unfold S_rad E_rad sRadSB uRadSB V_sphere
    ring
  refine ⟨hid, fun hcol => ?_⟩
  have hE_nn : 0 ≤ E_rad R T := by
    unfold E_rad uRadSB V_sphere
    positivity
  have hS_nn : 0 ≤ S_rad R T := by
    unfold S_rad sRadSB V_sphere
    positivity
  have hE_le : E_rad R T ≤ R / (2 * G) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hE3_le : E_rad R T ^ 3 ≤ (R / (2 * G)) ^ 3 :=
    pow_le_pow_left₀ hE_nn hE_le 3
  have hV_nn : 0 ≤ V_sphere R := by unfold V_sphere; positivity
  have hfac_nn : 0 ≤ (256 / 81 : ℝ) * (Real.pi ^ 2 / 15) * V_sphere R := by positivity
  have hS4_le : S_rad R T ^ 4 ≤ (128 * Real.pi ^ 3 / (3645 * G ^ 3)) * R ^ 6 := by
    calc S_rad R T ^ 4
        = (256 / 81 : ℝ) * (Real.pi ^ 2 / 15) * V_sphere R * (E_rad R T) ^ 3 := hid
      _ ≤ (256 / 81 : ℝ) * (Real.pi ^ 2 / 15) * V_sphere R * (R / (2 * G)) ^ 3 :=
          mul_le_mul_of_nonneg_left hE3_le hfac_nn
      _ = (128 * Real.pi ^ 3 / (3645 * G ^ 3)) * R ^ 6 := by
          unfold V_sphere
          field_simp [hG.ne']
          ring
  have hBH_pos : 0 < Real.pi * R ^ 2 / G := by positivity
  have hratio4 : (S_rad R T / (Real.pi * R ^ 2 / G)) ^ 4 ≤
      (128 / 3645 : ℝ) * (G / (Real.pi * R ^ 2)) := by
    rw [div_pow]
    have hdiv := div_le_div_of_nonneg_right hS4_le (pow_pos hBH_pos 4).le
    refine hdiv.trans_eq ?_
    field_simp [hG.ne', hR.ne', hpi.ne']
  refine ⟨hS4_le, hratio4, fun ε hε hR_thr => ?_⟩
  have h4_le : S_rad R T ^ 4 ≤ (ε * (Real.pi * R ^ 2 / G)) ^ 4 := by
    have hrhs_ge : (128 * Real.pi ^ 3 / (3645 * G ^ 3)) * R ^ 6 ≤
        (ε * (Real.pi * R ^ 2 / G)) ^ 4 := by
      have hmul : (128 * G / (3645 * Real.pi * ε ^ 4)) * (3645 * Real.pi ^ 4 * ε ^ 4 * R ^ 6 / G ^ 4) ≤
          R ^ 2 * (3645 * Real.pi ^ 4 * ε ^ 4 * R ^ 6 / G ^ 4) :=
        mul_le_mul_of_nonneg_right hR_thr (by positivity)
      have hL : (128 * G / (3645 * Real.pi * ε ^ 4)) * (3645 * Real.pi ^ 4 * ε ^ 4 * R ^ 6 / G ^ 4) =
          (128 * Real.pi ^ 3 / (3645 * G ^ 3)) * R ^ 6 * 3645 := by
        field_simp [hG.ne', hpi.ne', hε.ne']
      have hR' : R ^ 2 * (3645 * Real.pi ^ 4 * ε ^ 4 * R ^ 6 / G ^ 4) =
          (ε * (Real.pi * R ^ 2 / G)) ^ 4 * 3645 := by
        field_simp [hG.ne']
      rw [hL, hR'] at hmul
      linarith
    exact hS4_le.trans hrhs_ge
  exact (pow_le_pow_iff_left₀ hS_nn (by positivity) (by norm_num : 4 ≠ 0)).mp h4_le

private lemma vnEntropyMat_le_log_card {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hρ_psd : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    vnEntropyMat ρ hρ ≤ Real.log (Fintype.card ι : ℝ) := by
  have hp_eig := isProbDist_eigenvalues ρ hρ hρ_psd hρ_tr
  exact CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.2.1.2.2.1.2.2.1
    hρ.eigenvalues hp_eig

private lemma entanglement_holographic_cut_bound {ι_A : Type} [Fintype ι_A] [DecidableEq ι_A]
    [Nonempty ι_A] (ρ_A : Matrix ι_A ι_A ℂ) (hρ_A : ρ_A.IsHermitian)
    (hρ_psd : ρ_A.PosSemidef) (hρ_tr : ρ_A.trace = 1)
    (d_link k : ℕ) (_hd : 1 ≤ d_link) (hdim : Fintype.card ι_A ≤ d_link ^ k) :
    vnEntropyMat ρ_A hρ_A ≤ (k : ℝ) * Real.log (d_link : ℝ) := by
  have h1 := vnEntropyMat_le_log_card ρ_A hρ_A hρ_psd hρ_tr
  have hcard_pos : (0 : ℝ) < (Fintype.card ι_A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdimR : (Fintype.card ι_A : ℝ) ≤ (d_link : ℝ) ^ k := by exact_mod_cast hdim
  have hlog : Real.log (Fintype.card ι_A : ℝ) ≤ Real.log ((d_link : ℝ) ^ k) :=
    Real.log_le_log hcard_pos hdimR
  rw [Real.log_pow] at hlog
  exact h1.trans hlog

private lemma fcc12_card_loc : Fintype.card FCC12 = 864 :=
  CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1

private lemma fccAdj_symm_loc : ∀ x y : FCC12, fccAdj x y → fccAdj y x :=
  CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson.{0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1.1

private lemma graphEdgeCut_symm {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hadj : ∀ x y : V, adj x y → adj y x)
    (A : Finset V) :
    (graphEdgeCut adj A).card = (graphEdgeCut adj Aᶜ).card := by
  refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ he
    simp only [graphEdgeCut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at he ⊢
    exact ⟨he.2.1, not_not.mpr he.1, hadj u v he.2.2⟩
  · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · rintro ⟨v, u⟩ he
    simp only [graphEdgeCut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at he ⊢
    exact ⟨(u, v), ⟨not_not.mp he.2.1, he.1, hadj v u he.2.2⟩, rfl⟩

private lemma graphEdgeCut_le_deg {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] {d : ℕ} (step : V → Fin d → V)
    (hcov : ∀ u v : V, adj u v → ∃ e : Fin d, v = step u e) (B : Finset V) :
    (graphEdgeCut adj B).card ≤ d * B.card := by
  let img : Finset (V × V) :=
    (B ×ˢ (Finset.univ : Finset (Fin d))).image fun p => (p.1, step p.1 p.2)
  have hsub : graphEdgeCut adj B ⊆ img := by
    rintro ⟨u, v⟩ he
    simp only [graphEdgeCut, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases hcov u v he.2.2 with ⟨e, rfl⟩
    exact Finset.mem_image.mpr ⟨(u, e), Finset.mem_product.mpr ⟨he.1, Finset.mem_univ e⟩, rfl⟩
  calc (graphEdgeCut adj B).card
      ≤ img.card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ (Finset.univ : Finset (Fin d))).card := Finset.card_image_le
    _ = B.card * d := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = d * B.card := mul_comm _ _

private lemma fcc12_cut_symm [DecidableRel fccAdj] (A : Finset FCC12) :
    (graphEdgeCut fccAdj A).card = (graphEdgeCut fccAdj Aᶜ).card :=
  graphEdgeCut_symm fccAdj fccAdj_symm_loc A

private lemma fcc12_cut_le_12 [DecidableRel fccAdj] (B : Finset FCC12) :
    (graphEdgeCut fccAdj B).card ≤ 12 * B.card :=
  graphEdgeCut_le_deg fccAdj (fun x e => x + fccShiftVec e) (fun _ _ h => h) B

private lemma fcc12_cut_singleton [DecidableRel fccAdj] :
    (graphEdgeCut fccAdj ({(0 : FCC12)} : Finset FCC12)).card = 12 := by
  have hne0 : ∀ e : Fin 12, (0 : FCC12) + fccShiftVec e ≠ 0 := by
    intro e h0
    rw [zero_add] at h0
    have hs : fccShifts12 e = 0 := congrArg Subtype.val h0
    fin_cases e <;> exact absurd hs (by decide)
  let f : Fin 12 → FCC12 × FCC12 := fun e => (0, fccShiftVec e)
  have hinj : Function.Injective f := fun a b h =>
    fccShiftVec_inj_loc (Prod.mk.inj h).2
  have hbij : graphEdgeCut fccAdj ({(0 : FCC12)} : Finset FCC12) = Finset.univ.image f := by
    ext ⟨u, v⟩
    simp only [graphEdgeCut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_image, f]
    constructor
    · rintro ⟨rfl, _, ⟨e, rfl⟩⟩
      exact ⟨e, by simp only [zero_add]⟩
    · rintro ⟨e, he⟩
      rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_, ⟨e, by simp only [zero_add]⟩⟩
      simpa only [zero_add] using hne0 e
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma fcc12_graphEdgeCut_bounds [DecidableRel fccAdj] (A : Finset FCC12) :
    (graphEdgeCut fccAdj A).card = (graphEdgeCut fccAdj Aᶜ).card ∧
    (graphEdgeCut fccAdj A).card ≤ 12 * A.card ∧
    (graphEdgeCut fccAdj A).card ≤ 12 * min A.card (864 - A.card) ∧
    (graphEdgeCut fccAdj ({(0 : FCC12)} : Finset FCC12)).card = 12 := by
  have hsymm_card : (graphEdgeCut fccAdj A).card = (graphEdgeCut fccAdj Aᶜ).card :=
    fcc12_cut_symm A
  have hAc_card : Aᶜ.card = 864 - A.card := by
    rw [Finset.card_compl, fcc12_card_loc]
  have hmin : (graphEdgeCut fccAdj A).card ≤ 12 * min A.card (864 - A.card) := by
    rcases le_total A.card (864 - A.card) with h | h
    · rw [min_eq_left h]; exact fcc12_cut_le_12 A
    · rw [min_eq_right h, hsymm_card, ← hAc_card]; exact fcc12_cut_le_12 Aᶜ
  exact ⟨hsymm_card, fcc12_cut_le_12 A, hmin, fcc12_cut_singleton⟩

/-- **Headline Theorem 3 (`HolographicBound_FCCVolumeVsArea_CollapseCeiling_And_GraphCut`, `CRY-178`, `shape, not a result`):**
Answers `WAL-194` across all three counts:
1. **Count 1 (Naive `FCC` bulk site count vs boundary links: NOT holographic without gravity):**
   `4 * R^3 <= (fccBox R).card` (volume scaling), `fccBoxCutLinks R <= 72 * (2 * R + 1)^2` (area scaling),
   and `fccBoxCutLinks R < (fccBox R).card` for every `R >= 73`, alongside `HorizonThermodynamics` §3
   (`c_FCC_Z3 = 3 / sqrt 2 != 1/4`, `G_lat_FCC = sqrt 2 / (12 log 2)`).
2. **Count 2 (Casini-Bekenstein + gravitational collapse cutoff `2 G E <= R` -> `A/(4G)` & `A^{3/4}`):**
   `Delta S <= 2 * pi * R * Delta E <= (4 * pi * R^2) / (4 * G)` whenever `2 * G * Delta E <= R`, and
   the continuum 3D thermal radiation formulas (`uRadSB` proved via `PlancksLaw`, while `sRadSB`,
   `V_sphere`, `E_rad`, `S_rad` are defined by standard thermodynamic formulas in §3) obey
   `S_rad^4 = (256/81) (pi^2/15) V E_rad^3` and
   `S_rad^4 <= (128 pi^3 / (3645 G^3)) R^6` (`S_rad / (A/(4G)) -> 0` as `R -> infinity`).
3. **Count 3 (Graph boundary-cut entanglement holographic bound):**
   every density matrix `rho_A` on a boundary Hilbert space of dimension `<= d_link ^ k` obeys
   `vnEntropyMat rho_A <= k * log d_link`, instantiated directly on `FCC12` `graphEdgeCut fccAdj A`
   (`<= 12 * min(|A|, 864 - |A|) * log d_link`, with `|graphEdgeCut {0}| = 12`). -/
theorem HolographicBound_FCCVolumeVsArea_CollapseCeiling_And_GraphCut :
    ((∀ R : ℕ, 4 * R ^ 3 ≤ (fccBox R).card ∧ fccBoxCutLinks R ≤ 72 * (2 * R + 1) ^ 2) ∧
      (∀ R : ℕ, 73 ≤ R → fccBoxCutLinks R < (fccBox R).card) ∧
      (c_FCC_Z3 = 3 / Real.sqrt 2 ∧ c_FCC_Z3 ≠ 1 / 4 ∧
        G_lat_FCC = Real.sqrt 2 / (12 * Real.log 2))) ∧
    ((∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (H ρ : Matrix ι ι ℂ) (G R : ℝ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian),
        ρ.PosSemidef → ρ.trace = 1 → 0 < G → 0 < R →
        let σ := gibbsMat H hH (2 * Real.pi * R)
        let hσ := gibbsMat_isHermitian H hH (2 * Real.pi * R)
        2 * G * ((ρ * H).trace.re - (σ * H).trace.re) ≤ R →
          vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤ (4 * Real.pi * R ^ 2) / (4 * G)) ∧
      (∀ G R T : ℝ, 0 < G → 0 < R → 0 ≤ T →
        S_rad R T ^ 4 = (256 / 81 : ℝ) * (Real.pi ^ 2 / 15) * V_sphere R * (E_rad R T) ^ 3 ∧
        (2 * G * E_rad R T ≤ R →
          S_rad R T ^ 4 ≤ (128 * Real.pi ^ 3 / (3645 * G ^ 3)) * R ^ 6 ∧
          (S_rad R T / (Real.pi * R ^ 2 / G)) ^ 4 ≤ (128 / 3645 : ℝ) * (G / (Real.pi * R ^ 2)) ∧
          ∀ ε : ℝ, 0 < ε → (128 * G / (3645 * Real.pi * ε ^ 4)) ≤ R ^ 2 →
            S_rad R T ≤ ε * (Real.pi * R ^ 2 / G)))) ∧
    ((∀ {ι_A : Type} [Fintype ι_A] [DecidableEq ι_A] [Nonempty ι_A]
        (ρ_A : Matrix ι_A ι_A ℂ) (hρ_A : ρ_A.IsHermitian),
        ρ_A.PosSemidef → ρ_A.trace = 1 →
        vnEntropyMat ρ_A hρ_A ≤ Real.log (Fintype.card ι_A : ℝ) ∧
        ∀ d_link k : ℕ, 1 ≤ d_link → Fintype.card ι_A ≤ d_link ^ k →
          vnEntropyMat ρ_A hρ_A ≤ (k : ℝ) * Real.log (d_link : ℝ)) ∧
      (∀ [DecidableRel fccAdj] (A : Finset FCC12),
        (graphEdgeCut fccAdj A).card = (graphEdgeCut fccAdj Aᶜ).card ∧
        (graphEdgeCut fccAdj A).card ≤ 12 * min A.card (864 - A.card) ∧
        (graphEdgeCut fccAdj ({(0 : FCC12)} : Finset FCC12)).card = 12) ∧
      (∀ [DecidableRel fccAdj] (A : Finset FCC12)
        {ι_A : Type} [Fintype ι_A] [DecidableEq ι_A] [Nonempty ι_A]
        (ρ_A : Matrix ι_A ι_A ℂ) (hρ_A : ρ_A.IsHermitian) (d_link : ℕ),
        ρ_A.PosSemidef → ρ_A.trace = 1 → 1 ≤ d_link →
        Fintype.card ι_A ≤ d_link ^ (graphEdgeCut fccAdj A).card →
        vnEntropyMat ρ_A hρ_A ≤ ((graphEdgeCut fccAdj A).card : ℝ) * Real.log (d_link : ℝ) ∧
        ((graphEdgeCut fccAdj A).card : ℝ) * Real.log (d_link : ℝ) ≤
          12 * (min A.card (864 - A.card) : ℝ) * Real.log (d_link : ℝ))) := by
  have hfcc_obs := AreaOverFour_Uniqueness_And_FCCBoundaryObstruction.2
  refine ⟨⟨fun R => ⟨fccBox_card_ge R, fccBoxCutLinks_le R⟩,
      fccBox_volume_beats_area,
      ⟨hfcc_obs.1, hfcc_obs.2.2.2.2.2.2.1, hfcc_obs.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨fun H ρ G R hH hρ hρp hρt hG hR hcol =>
        (casini_collapse_holographic_ceiling H ρ G R hH hρ hρp hρt hG hR hcol).1,
      rad_thooft_area_three_quarters⟩,
    ⟨fun ρ_A hρ_A hρp hρt => ⟨vnEntropyMat_le_log_card ρ_A hρ_A hρp hρt,
        fun d_link k hd hdim => entanglement_holographic_cut_bound ρ_A hρ_A hρp hρt d_link k hd hdim⟩,
      fun A => ⟨(fcc12_graphEdgeCut_bounds A).1, (fcc12_graphEdgeCut_bounds A).2.2.1,
        (fcc12_graphEdgeCut_bounds A).2.2.2⟩,
      ?_⟩⟩
  intro _ A ι_A _ _ _ ρ_A hρ_A d_link hρp hρt hd hdim
  have hcut := entanglement_holographic_cut_bound ρ_A hρ_A hρp hρt d_link
    (graphEdgeCut fccAdj A).card hd hdim
  have hlog_nn : 0 ≤ Real.log (d_link : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hle864 : A.card ≤ 864 := by
    have := Finset.card_le_univ A
    rwa [fcc12_card_loc] at this
  have hbd : ((graphEdgeCut fccAdj A).card : ℝ) ≤ 12 * (min A.card (864 - A.card) : ℝ) := by
    have hnat : (graphEdgeCut fccAdj A).card ≤ 12 * min A.card (864 - A.card) :=
      (fcc12_graphEdgeCut_bounds A).2.2.1
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    simp only [Nat.cast_mul, Nat.cast_min, Nat.cast_sub hle864, Nat.cast_ofNat] at hR
    exact hR
  exact ⟨hcut, mul_le_mul_of_nonneg_right hbd hlog_nn⟩


/-! ## §4 `3+1D` Stefan-Boltzmann Evaporation Closure (`CRY-176`) & Unconditional Tripartite Gaussian Hayden-Preskill (`CRY-179`) -/

/-- `3+1D` geometric-optics Stefan-Boltzmann Hawking evaporation rate constant
`C_SB(G) = 1 / (15360 * pi * G^2)`. -/
noncomputable def C_SB (G : ℝ) : ℝ :=
  1 / (15360 * Real.pi * G ^ 2)

/-- Exact `3+1D` geometric-optics Stefan-Boltzmann evaporation lifetime
`t_evap_SB(M_0, G) = 5120 * pi * G^2 * M_0^3`. -/
noncomputable def t_evap_SB (M₀ G : ℝ) : ℝ :=
  5120 * Real.pi * G ^ 2 * M₀ ^ 3

/-- Subsystem correlation block on `alphaR (+) alphaL` inside a tripartite `(alphaR (+) alphaE) (+) alphaL`
pure Gaussian projector `C`. -/
def tripartiteRL_block {αR αE αL : Type}
    (C : Matrix ((αR ⊕ αE) ⊕ αL) ((αR ⊕ αE) ⊕ αL) ℂ) :
    Matrix (αR ⊕ αL) (αR ⊕ αL) ℂ :=
  let e : (αR ⊕ αE) ⊕ αL ≃ αE ⊕ (αR ⊕ αL) :=
    ((Equiv.sumComm αR αE).sumCongr (Equiv.refl αL)).trans (Equiv.sumAssoc αE αR αL)
  C.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)

/-- Subsystem correlation block on `alphaE (+) alphaL` inside a tripartite `(alphaR (+) alphaE) (+) alphaL`
pure Gaussian projector `C`. -/
def tripartiteEL_block {αR αE αL : Type}
    (C : Matrix ((αR ⊕ αE) ⊕ αL) ((αR ⊕ αE) ⊕ αL) ℂ) :
    Matrix (αE ⊕ αL) (αE ⊕ αL) ℂ :=
  let e : (αR ⊕ αE) ⊕ αL ≃ αR ⊕ (αE ⊕ αL) := Equiv.sumAssoc αR αE αL
  C.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)

private lemma sb_evaporation_closure (G M₀ t : ℝ) (hG : 0 < G) (hM₀ : 0 < M₀)
    (ht : t < t_evap_SB M₀ G) :
    (∀ T : ℝ, 0 < T →
      uRadSB T = ∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω) ∧
    (∀ M : ℝ, 0 < M →
      (1 / 4 : ℝ) * horizonAreaSchw G M * uRadSB (tempHawking G M) = C_SB G / M ^ 2) ∧
    0 < C_SB G ∧
    t_evap_SB M₀ G = M₀ ^ 3 / (3 * C_SB G) ∧
    0 < M_evap M₀ (C_SB G) t ∧
    M_evap M₀ (C_SB G) t ^ 3 = M₀ ^ 3 - 3 * C_SB G * t ∧
    HasDerivAt (M_evap M₀ (C_SB G))
      (-(1 / 4 : ℝ) * horizonAreaSchw G (M_evap M₀ (C_SB G) t) *
        uRadSB (tempHawking G (M_evap M₀ (C_SB G) t))) t ∧
    M_evap M₀ (C_SB G) 0 = M₀ ∧
    M_evap M₀ (C_SB G) (t_evap_SB M₀ G) = 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have huRad_int : ∀ T : ℝ, 0 < T →
      uRadSB T = ∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω := by
    intro T hT
    have hsb := (Planck_Spectrum_RayleighJeans_Wien_And_StefanBoltzmann.2 (1 / T)
      (one_div_pos.mpr hT)).2.2.2
    rw [hsb, one_div_one_div]
    rfl
  have hC_pos : 0 < C_SB G := by unfold C_SB; positivity
  have htev_eq : t_evap_SB M₀ G = M₀ ^ 3 / (3 * C_SB G) := by
    unfold t_evap_SB C_SB
    field_simp [hpi.ne', hG.ne']
    ring
  have hTeq : ∀ M : ℝ, 0 < M → tempHawking G M = 1 / (8 * Real.pi * G * M) := fun M hM =>
    (RindlerLimit_UnruhTolman_ConicalRegularity_And_HawkingTemperature.2.1 G M hG hM).2.1
  have hlum : ∀ M : ℝ, 0 < M →
      (1 / 4 : ℝ) * horizonAreaSchw G M * uRadSB (tempHawking G M) = C_SB G / M ^ 2 := by
    intro M hM
    rw [hTeq M hM]
    unfold horizonAreaSchw uRadSB C_SB
    field_simp [hpi.ne', hG.ne', hM.ne']
    ring
  have ht' : t < M₀ ^ 3 / (3 * C_SB G) := htev_eq ▸ ht
  obtain ⟨hMt_pos, hMt_cube, hderiv, hM0, hMend⟩ :=
    RindlerLimit_UnruhTolman_ConicalRegularity_And_HawkingTemperature.2.2.2
      M₀ (C_SB G) t hM₀ hC_pos ht'
  have hderiv' : HasDerivAt (M_evap M₀ (C_SB G))
      (-(1 / 4 : ℝ) * horizonAreaSchw G (M_evap M₀ (C_SB G) t) *
        uRadSB (tempHawking G (M_evap M₀ (C_SB G) t))) t := by
    refine hderiv.congr_deriv ?_
    have hL := hlum (M_evap M₀ (C_SB G) t) hMt_pos
    calc -(C_SB G) / M_evap M₀ (C_SB G) t ^ 2
        = -(C_SB G / M_evap M₀ (C_SB G) t ^ 2) := neg_div _ _
      _ = -((1 / 4 : ℝ) * horizonAreaSchw G (M_evap M₀ (C_SB G) t) *
            uRadSB (tempHawking G (M_evap M₀ (C_SB G) t))) := by rw [hL]
      _ = -(1 / 4 : ℝ) * horizonAreaSchw G (M_evap M₀ (C_SB G) t) *
            uRadSB (tempHawking G (M_evap M₀ (C_SB G) t)) := by ring
  rw [← htev_eq] at hMend
  exact ⟨huRad_int, hlum, hC_pos, htev_eq, hMt_pos, hMt_cube, hderiv', hM0, hMend⟩

private lemma tripartite_gaussian_hayden_preskill {αR αE αL : Type}
    [Fintype αR] [DecidableEq αR] [Fintype αE] [DecidableEq αE] [Fintype αL] [DecidableEq αL]
    (C : Matrix ((αR ⊕ αE) ⊕ αL) ((αR ⊕ αE) ⊕ αL) ℂ)
    (hC : C.IsHermitian) (hC2 : C * C = C) :
    let C_RE := projBlockAA C
    let C_L := projBlockBB C
    let C_R := projBlockAA C_RE
    let C_E := projBlockBB C_RE
    let C_RL := tripartiteRL_block C
    let C_EL := tripartiteEL_block C
    ∃ (hR : C_R.IsHermitian) (hE : C_E.IsHermitian) (hL : C_L.IsHermitian)
      (hRE : C_RE.IsHermitian) (hRL : C_RL.IsHermitian) (hEL : C_EL.IsHermitian),
      let S_R := peschelEntropy C_R hR
      let S_E := peschelEntropy C_E hE
      let S_L := peschelEntropy C_L hL
      let S_RE := peschelEntropy C_RE hRE
      let S_RL := peschelEntropy C_RL hRL
      let S_EL := peschelEntropy C_EL hEL
      S_RE = S_L ∧
      S_RL = S_E ∧
      S_EL = S_R ∧
      mutualInfo S_R S_E S_RE + mutualInfo S_R S_L S_RL = 2 * S_R ∧
      mutualInfo S_E S_L S_EL = S_E + S_L - S_R ∧
      (mutualInfo S_R S_E S_RE = 0 → mutualInfo S_R S_L S_RL = 2 * S_R) := by
  intro C_RE C_L C_R C_E C_RL C_EL
  obtain ⟨hRE, hL, _, _, _, _, _, _, _, _, hS_RE_L, _, _⟩ :=
    page_curve_block_duality.1 C hC hC2
  let e2 : (αR ⊕ αE) ⊕ αL ≃ αE ⊕ (αR ⊕ αL) :=
    ((Equiv.sumComm αR αE).sumCongr (Equiv.refl αL)).trans (Equiv.sumAssoc αE αR αL)
  obtain ⟨hE2, hRL2, hS_E_RL, _, _⟩ := page_curve_block_duality.2 e2 C hC hC2
  have hE_eq : C.submatrix (e2.symm ∘ Sum.inl) (e2.symm ∘ Sum.inl) = C_E := by
    ext i j; rfl
  have hRL_eq : C.submatrix (e2.symm ∘ Sum.inr) (e2.symm ∘ Sum.inr) = C_RL := rfl
  have hE : C_E.IsHermitian := hE_eq ▸ hE2
  have hRL : C_RL.IsHermitian := hRL_eq ▸ hRL2
  let e3 : (αR ⊕ αE) ⊕ αL ≃ αR ⊕ (αE ⊕ αL) := Equiv.sumAssoc αR αE αL
  obtain ⟨hR3, hEL3, hS_R_EL, _, _⟩ := page_curve_block_duality.2 e3 C hC hC2
  have hR_eq : C.submatrix (e3.symm ∘ Sum.inl) (e3.symm ∘ Sum.inl) = C_R := by
    ext i j; rfl
  have hEL_eq : C.submatrix (e3.symm ∘ Sum.inr) (e3.symm ∘ Sum.inr) = C_EL := rfl
  have hR : C_R.IsHermitian := hR_eq ▸ hR3
  have hEL : C_EL.IsHermitian := hEL_eq ▸ hEL3
  have hS_RE : peschelEntropy C_RE hRE = peschelEntropy C_L hL := hS_RE_L
  have hS_RL : peschelEntropy C_RL hRL = peschelEntropy C_E hE := by
    rw [← peschelEntropy_congr_loc hRL_eq hRL2 hRL, ← peschelEntropy_congr_loc hE_eq hE2 hE]
    exact hS_E_RL.symm
  have hS_EL : peschelEntropy C_EL hEL = peschelEntropy C_R hR := by
    rw [← peschelEntropy_congr_loc hEL_eq hEL3 hEL, ← peschelEntropy_congr_loc hR_eq hR3 hR]
    exact hS_R_EL.symm
  refine ⟨hR, hE, hL, hRE, hRL, hEL, hS_RE, hS_RL, hS_EL, ?_, ?_, ?_⟩
  · unfold mutualInfo
    rw [hS_RE, hS_RL]
    ring
  · unfold mutualInfo
    rw [hS_EL]
  · intro h0
    unfold mutualInfo at h0 ⊢
    rw [hS_RE] at h0
    rw [hS_RL]
    linarith

/-- **Headline Theorem 4 (`HawkingEvaporation_3DStefanBoltzmann_And_TripartitePageHaydenPreskill`, `CRY-176`, `CRY-179`, `shape, not a result`):**
1. **`CRY-176` (`3+1D` Stefan-Boltzmann Hawking Evaporation Closure):**
   Wires `PlancksLaw.uPlanck` (`PlancksLaw.Planck_Spectrum_RayleighJeans_Wien_And_StefanBoltzmann`)
   and `HorizonThermodynamics` (`horizonAreaSchw`, `tempHawking`, `M_evap`) to prove:
   - `(1/4) * horizonAreaSchw G M * uRadSB (tempHawking G M) = C_SB G / M^2` with `C_SB G = 1 / (15360 * pi * G^2)`,
   - `M(t) = M_evap M_0 (C_SB G) t` solves `HasDerivAt M (-(1/4) A_H(M(t)) uRadSB(T_H(M(t)))) t`
     and vanishes at `t_evap_SB = 5120 * pi * G^2 * M_0^3`,
   - paired with `QuaternionicE1GravityAndHorizonWalk.Phi_Dirac` (`(pi/12) T_H^2`) and `1+1D`
     autonomous evaporation (`Z5AnarchyDW45EscapeAndBlochHorizonNoGo`).
2. **`CRY-179` (Unconditional Tripartite Gaussian Hayden-Preskill Complementarity from `C * C = C`):**
   For ANY pure Gaussian fermionic correlation projector `C` on `(alphaR (+) alphaE) (+) alphaL`
   (`C.IsHermitian`, `C * C = C`), `page_curve_block_duality` proves `S(R u E) = S(L)`,
   `S(R u L) = S(E)`, and `S(E u L) = S(R)` unconditionally from `C * C = C`, yielding
   `mutualInfo S_R S_E S_RE + mutualInfo S_R S_L S_RL = 2 * S_R` and
   `mutualInfo S_E S_L S_EL = S_E + S_L - S_R`, paired with time-dependent `cayleyPGTrajectory dt v`
   unitary preservation. -/
theorem HawkingEvaporation_3DStefanBoltzmann_And_TripartitePageHaydenPreskill :
    ((∀ T : ℝ, 0 < T → uRadSB T = ∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω) ∧
      (∀ G M : ℝ, 0 < G → 0 < M →
        (1 / 4 : ℝ) * horizonAreaSchw G M * uRadSB (tempHawking G M) = C_SB G / M ^ 2) ∧
      (∀ G M₀ t : ℝ, 0 < G → 0 < M₀ → 0 ≤ t → t < t_evap_SB M₀ G →
        0 < M_evap M₀ (C_SB G) t ∧
        M_evap M₀ (C_SB G) t ^ 3 = M₀ ^ 3 - 3 * C_SB G * t ∧
        HasDerivAt (M_evap M₀ (C_SB G))
          (-(1 / 4 : ℝ) * horizonAreaSchw G (M_evap M₀ (C_SB G) t) *
            uRadSB (tempHawking G (M_evap M₀ (C_SB G) t))) t ∧
        M_evap M₀ (C_SB G) 0 = M₀ ∧
        M_evap M₀ (C_SB G) (t_evap_SB M₀ G) = 0 ∧
        t_evap_SB M₀ G = 5120 * Real.pi * G ^ 2 * M₀ ^ 3) ∧
      (∀ G M : ℝ, 0 < G → 0 < M →
        Phi_Dirac (tempHawking G M) = (Real.pi / 12) * tempHawking G M ^ 2 ∧
        dS_Dirac (tempHawking G M) = (Real.pi / 6) * tempHawking G M) ∧
      (∀ M₀ γ G t : ℝ, 0 < M₀ → 0 < γ → 0 < G → 0 ≤ t → t < t_evap_auto M₀ γ G →
        HasDerivAt (M_evap M₀ (c_evap γ G))
          (-γ * Phi_Dirac (tempHawking G (M_evap M₀ (c_evap γ G) t))) t)) ∧
    ((∀ {αR αE αL : Type} [Fintype αR] [DecidableEq αR] [Fintype αE] [DecidableEq αE]
        [Fintype αL] [DecidableEq αL]
        (C : Matrix ((αR ⊕ αE) ⊕ αL) ((αR ⊕ αE) ⊕ αL) ℂ),
        C.IsHermitian → C * C = C →
        let C_RE := projBlockAA C
        let C_L := projBlockBB C
        let C_R := projBlockAA C_RE
        let C_E := projBlockBB C_RE
        let C_RL := tripartiteRL_block C
        let C_EL := tripartiteEL_block C
        ∃ (hR : C_R.IsHermitian) (hE : C_E.IsHermitian) (hL : C_L.IsHermitian)
          (hRE : C_RE.IsHermitian) (hRL : C_RL.IsHermitian) (hEL : C_EL.IsHermitian),
          let S_R := peschelEntropy C_R hR
          let S_E := peschelEntropy C_E hE
          let S_L := peschelEntropy C_L hL
          let S_RE := peschelEntropy C_RE hRE
          let S_RL := peschelEntropy C_RL hRL
          let S_EL := peschelEntropy C_EL hEL
          S_RE = S_L ∧
          S_RL = S_E ∧
          S_EL = S_R ∧
          mutualInfo S_R S_E S_RE + mutualInfo S_R S_L S_RL = 2 * S_R ∧
          mutualInfo S_E S_L S_EL = S_E + S_L - S_R ∧
          (mutualInfo S_R S_E S_RE = 0 → mutualInfo S_R S_L S_RL = 2 * S_R)) ∧
      (∀ (M : ℕ) (dt : ℝ) (v : ℕ → Fin M → ℝ) (C0 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℂ),
        C0.IsHermitian → C0 * C0 = C0 →
        ∀ k : ℕ,
          let Ck := cayleyPGTrajectory dt v C0 k
          ∃ hCk : Ck.IsHermitian,
            Ck * Ck = Ck ∧ Ck.trace = C0.trace ∧ peschelEntropy Ck hCk = 0)) := by
  have hsb1 := sb_evaporation_closure 1 1 0 (by norm_num) (by norm_num) (by unfold t_evap_SB; positivity)
  have h1d := FermionicBogoliubov_CAR_HawkingSpectrum_And_DiracFlux.2.2.2.2.2.2
  have hauto := BlochZeroSum_WormholeParity_And_AutonomousEvapODE.2.2.1
  refine ⟨⟨hsb1.1, fun G M hG hM => ?_, fun G M₀ t hG hM₀ _ht0 ht => ?_,
      fun G M hG hM => ⟨(h1d G M hG hM).2.2.1, (h1d G M hG hM).2.2.2⟩,
      fun M₀ γ G t hM₀ hγ hG ht0 ht => (hauto M₀ γ G t hM₀ hγ hG ht0 ht).2.2.1⟩,
    ⟨fun C hC hC2 => tripartite_gaussian_hayden_preskill C hC hC2,
      fun M dt v C0 hC0 hC02 k => ?_⟩⟩
  · exact (sb_evaporation_closure G M 0 hG hM (by unfold t_evap_SB; positivity)).2.1 M hM
  · obtain ⟨_, _, _, _, h1, h2, h3, h4, h5⟩ := sb_evaporation_closure G M₀ t hG hM₀ ht
    exact ⟨h1, h2, h3, h4, h5, rfl⟩
  · obtain ⟨hCk, hCk2, hCktr, _, hSk⟩ :=
      peschel_unitary_evolution_invariants.2.2 M dt v C0 hC0 hC02 k
    exact ⟨hCk, hCk2, hCktr, hSk⟩


/-! ## §5 Master Bundled Clean-Crystal Theorem & Axiom Verification -/

/-- **Master Theorem (`CasiniBekenstein_SecondLaw_Holography_And_Evaporation_master`, `CRY-182`, `CRY-175`, `CRY-178`, `CRY-176`, `CRY-179`, `shape, not a result`):**
Bundles the core headline results from §§1-4 in one clean-crystal theorem:
1. `CRY-182`: Gibbs-state relative-entropy positivity `0 <= qRelEntropy rho (gibbsMat H hH (2*pi*R))`,
   Casini modular bound (`Delta S <= 2 * pi * R * Delta E` with equality iff `rho = gibbsMat ...`),
   and `Even32` / `E8Root240` unsubtracted species violation at `E * R = 1/10`
   (general two-state Klein equality, `N_sp`-sector additivity, and general `N_sp` breakdown live in Theorem 1).
2. `CRY-175`: `vnEntropyMat` unitary invariance, diagonal pinching `vnEntropyMat rho <= shannonEntropy (diagProb rho)`,
   Spohn non-negative entropy production, and `FCC12` `W_FCC12` H-theorem
   (Poincare / `Turn.turn^[30]` recurrence, `cayleyPGTrajectory` subsystem entanglement growth,
   log-sum inequality, and general discrete DPI live in Theorem 2).
3. `CRY-178`: `fccBoxCutLinks R < (fccBox R).card` for `R >= 73`, collapse ceiling
   `Delta S <= (4*pi*R^2)/(4*G)`, 3D radiation bound `S_rad^4 <= (128 * pi^3 / (3645 * G^3)) * R^6`,
   and `FCC12` graph-cut ceiling `vnEntropyMat rho_A <= |(graphEdgeCut fccAdj A)| * log d_link`
   (`4*R^3 <= (fccBox R).card`, `fccBoxCutLinks R <= 72*(2R+1)^2`, and `c_FCC_Z3 != 1/4` live in Theorem 3).
4. `CRY-176`: `3+1D` Stefan-Boltzmann evaporation ODE `HasDerivAt (M_evap M_0 (C_SB G)) (-(1/4) A_H uRadSB(T_H)) t`
   and vanishing at `t_evap_SB M_0 G` (`(1/4) A_H uRadSB(T_H) = C_SB / M^2` luminosity identity and
   explicit `t_evap_SB = 5120 * pi * G^2 * M_0^3` formula live in Theorem 4).
5. `CRY-179`: Tripartite Gaussian Hayden-Preskill mutual-information identity
   `I(R:E) + I(R:L) = 2 S_R` directly from `C * C = C`
   (individual block dualities `S_RE = S_L`, `S_RL = S_E`, `S_EL = S_R` and `I(E:L) = S_E + S_L - S_R`
   live in Theorem 4). -/
theorem CasiniBekenstein_SecondLaw_Holography_And_Evaporation_master :
    ((∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (H ρ : Matrix ι ι ℂ) (R : ℝ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian),
        ρ.PosSemidef → ρ.trace = 1 →
        let σ := gibbsMat H hH (2 * Real.pi * R)
        let hσ := gibbsMat_isHermitian H hH (2 * Real.pi * R)
        0 ≤ qRelEntropy ρ σ hρ hσ ∧
        vnEntropyMat ρ hρ - vnEntropyMat σ hσ ≤
          2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) ∧
        (vnEntropyMat ρ hρ - vnEntropyMat σ hσ =
          2 * Real.pi * R * ((ρ * H).trace.re - (σ * H).trace.re) ↔ ρ = σ)) ∧
      (bekensteinBound (1 / 10) 1 < Real.log (Fintype.card Even32 : ℝ) ∧
        bekensteinBound (1 / 10) 1 < Real.log (Fintype.card E8Root240 : ℝ))) ∧
    ((∀ {ι : Type} [Fintype ι] [DecidableEq ι] (U ρ : Matrix ι ι ℂ),
        Uᴴ * U = 1 → U * Uᴴ = 1 → (hρ : ρ.IsHermitian) →
        ∃ hρ' : (U * ρ * Uᴴ).IsHermitian, vnEntropyMat (U * ρ * Uᴴ) hρ' = vnEntropyMat ρ hρ) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian),
        ρ.PosSemidef → ρ.trace = 1 → vnEntropyMat ρ hρ ≤ shannonEntropy (diagProb ρ)) ∧
      (∀ {S : Type} [Fintype S] [Nonempty S] (W : Matrix S S ℝ) (E p : S → ℝ) (β : ℝ),
        IsColStochastic W → W *ᵥ gibbsDist E β = gibbsDist E β → IsProbDist p →
        0 ≤ klDiv p (gibbsDist E β) - klDiv (W *ᵥ p) (gibbsDist E β) ∧
        klDiv p (gibbsDist E β) - klDiv (W *ᵥ p) (gibbsDist E β) =
          (shannonEntropy (W *ᵥ p) - shannonEntropy p) -
            β * (meanEnergy (W *ᵥ p) E - meanEnergy p E)) ∧
      (∀ p : FCC12 → ℝ, IsProbDist p → shannonEntropy p ≤ shannonEntropy (W_FCC12 *ᵥ p))) ∧
    ((∀ R : ℕ, 73 ≤ R → fccBoxCutLinks R < (fccBox R).card) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (H ρ : Matrix ι ι ℂ) (G R : ℝ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian),
        ρ.PosSemidef → ρ.trace = 1 → 0 < G → 0 < R →
        2 * G * ((ρ * H).trace.re - (gibbsMat H hH (2 * Real.pi * R) * H).trace.re) ≤ R →
          vnEntropyMat ρ hρ - vnEntropyMat (gibbsMat H hH (2 * Real.pi * R))
              (gibbsMat_isHermitian H hH (2 * Real.pi * R)) ≤
            (4 * Real.pi * R ^ 2) / (4 * G)) ∧
      (∀ G R T : ℝ, 0 < G → 0 < R → 0 ≤ T → 2 * G * E_rad R T ≤ R →
        S_rad R T ^ 4 ≤ (128 * Real.pi ^ 3 / (3645 * G ^ 3)) * R ^ 6) ∧
      (∀ [DecidableRel fccAdj] (A : Finset FCC12)
        {ι_A : Type} [Fintype ι_A] [DecidableEq ι_A] [Nonempty ι_A]
        (ρ_A : Matrix ι_A ι_A ℂ) (hρ_A : ρ_A.IsHermitian) (d_link : ℕ),
        ρ_A.PosSemidef → ρ_A.trace = 1 → 1 ≤ d_link →
        Fintype.card ι_A ≤ d_link ^ (graphEdgeCut fccAdj A).card →
        vnEntropyMat ρ_A hρ_A ≤ ((graphEdgeCut fccAdj A).card : ℝ) * Real.log (d_link : ℝ))) ∧
    ((∀ G M₀ t : ℝ, 0 < G → 0 < M₀ → 0 ≤ t → t < t_evap_SB M₀ G →
        HasDerivAt (M_evap M₀ (C_SB G))
          (-(1 / 4 : ℝ) * horizonAreaSchw G (M_evap M₀ (C_SB G) t) *
            uRadSB (tempHawking G (M_evap M₀ (C_SB G) t))) t ∧
        M_evap M₀ (C_SB G) (t_evap_SB M₀ G) = 0) ∧
      (∀ {αR αE αL : Type} [Fintype αR] [DecidableEq αR] [Fintype αE] [DecidableEq αE]
        [Fintype αL] [DecidableEq αL]
        (C : Matrix ((αR ⊕ αE) ⊕ αL) ((αR ⊕ αE) ⊕ αL) ℂ),
        C.IsHermitian → C * C = C →
        let C_RE := projBlockAA C
        let C_L := projBlockBB C
        let C_R := projBlockAA C_RE
        let C_E := projBlockBB C_RE
        let C_RL := tripartiteRL_block C
        ∃ (hR : C_R.IsHermitian) (hE : C_E.IsHermitian) (hL : C_L.IsHermitian)
          (hRE : C_RE.IsHermitian) (hRL : C_RL.IsHermitian),
          mutualInfo (peschelEntropy C_R hR) (peschelEntropy C_E hE) (peschelEntropy C_RE hRE) +
            mutualInfo (peschelEntropy C_R hR) (peschelEntropy C_L hL) (peschelEntropy C_RL hRL) =
            2 * peschelEntropy C_R hR)) := by
  obtain ⟨hKlein, hCasini, _, _, _, _, hSp⟩ :=
    Casini_QuantumRelativeEntropy_BekensteinBound_And_SpeciesContrast
  obtain ⟨⟨hU, _⟩, ⟨hPinch, _⟩, _, ⟨_, _, hSpohn, _, hFCC⟩⟩ :=
    SecondLawInTime_UnitaryInvariance_Pinching_DPI_Spohn_And_FCC12
  obtain ⟨⟨_, hBox, _⟩, ⟨hCol, hRad⟩, ⟨_, _, hCut⟩⟩ :=
    HolographicBound_FCCVolumeVsArea_CollapseCeiling_And_GraphCut
  obtain ⟨⟨_, _, hSB, _⟩, ⟨hHP, _⟩⟩ :=
    HawkingEvaporation_3DStefanBoltzmann_And_TripartitePageHaydenPreskill
  refine ⟨⟨fun H ρ R hH hρ hρp hρt => ?_, hSp⟩,
    ⟨fun U ρ hUL hUR hρ => let ⟨hρ', _, hS, _⟩ := hU U ρ hUL hUR hρ; ⟨hρ', hS⟩,
      fun ρ hρ hρp hρt => (hPinch ρ hρ hρp hρt).2,
      fun W E p β hW hstat hp => (hSpohn W E p β hW hstat hp).2,
      fun p hp => (hFCC.2.2.2.1 p hp).2⟩,
    ⟨hBox, hCol, fun G R T hG hR hT hE => ((hRad G R T hG hR hT).2 hE).1, ?_⟩,
    ⟨fun G M₀ t hG hM₀ ht0 ht =>
        ⟨(hSB G M₀ t hG hM₀ ht0 ht).2.2.1, (hSB G M₀ t hG hM₀ ht0 ht).2.2.2.2.1⟩,
      fun C hC hC2 => ?_⟩⟩
  · have hσ_tr := gibbsMat_trace H hH (2 * Real.pi * R)
    have hσ_pos := (gibbsMat_eigenvalues_multiset H hH (2 * Real.pi * R)).2.2.1
    have hk := (hKlein ρ (gibbsMat H hH (2 * Real.pi * R)) hρ
      (gibbsMat_isHermitian H hH (2 * Real.pi * R)) hρp hρt hσ_pos hσ_tr).1
    obtain ⟨_, hbd, heq⟩ := hCasini H ρ R hH hρ hρp hρt
    exact ⟨hk, hbd, heq⟩
  · intro _ A ι_A _ _ _ ρ_A hρ_A d_link hρp hρt hd hdim
    exact (hCut A ρ_A hρ_A d_link hρp hρt hd hdim).1
  · obtain ⟨hR, hE, hL, hRE, hRL, _, _, _, _, hHP_id, _⟩ := hHP C hC hC2
    exact ⟨hR, hE, hL, hRE, hRL, hHP_id⟩

#print axioms Casini_QuantumRelativeEntropy_BekensteinBound_And_SpeciesContrast
#print axioms SecondLawInTime_UnitaryInvariance_Pinching_DPI_Spohn_And_FCC12
#print axioms HolographicBound_FCCVolumeVsArea_CollapseCeiling_And_GraphCut
#print axioms HawkingEvaporation_3DStefanBoltzmann_And_TripartitePageHaydenPreskill
#print axioms CasiniBekenstein_SecondLaw_Holography_And_Evaporation_master

end Reached.CasiniBekensteinSecondLawAndHolography
