import Mathlib
import Reached.PathIntegralAndAharonovBohm
import Physics.SpaceTime.PauliAndOscillator
import Reached.ReversibleComputationAndLandauer
import Reached.ThermodynamicsAndBoltzmann
import Reached.NewtonAndRedshift
import Reached.PlancksLaw

/-!
# Maxwell's Demon Szilard-Landauer Cycle and Gravitational Tolman Equilibrium

**Records:** CRY-111, CRY-116, CRY-445
**Shows:**
- Proves the main results (fin2_cases, cl10DemonSort_invol_check, fin32_isEven_card_check, fccShifts0_0_check, zmod12_add1_parity_check, zmod12_sub1_parity_check, fin2_erase0_check, green0Nat_zero_val) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Maxwells Demon And Tolman] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.MaxwellsDemonAndTolman

open Matrix BigOperators Filter Topology MeasureTheory Set
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Reached.PathIntegralAndAharonovBohm
open Physics.SpaceTime.PauliAndOscillator
open Reached.ReversibleComputationAndLandauer
open Reached.ThermodynamicsAndBoltzmann
open Reached.NewtonAndRedshift
open Reached.PlancksLaw

/-! ## §0 Common Finite-State, Decision, and Probability Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma cl10DemonSort_invol_check :
    ∀ p : Fin 32 × Bool, cl10DemonSort (cl10DemonSort p) = p := by
  decide

private lemma fin32_isEven_card_check :
    (Finset.univ.filter fun a : Fin 32 => isEven32 a = true).card = 16 := by
  decide

private lemma fccShifts0_0_check : fccShifts12 0 0 = 1 := by
  decide

private lemma zmod12_add1_parity_check :
    ∀ a : ZMod 12, ((a + 1).val % 2 == 0) = !(a.val % 2 == 0) := by
  decide

private lemma zmod12_sub1_parity_check :
    ∀ a : ZMod 12, ((a - 1).val % 2 == 0) = !(a.val % 2 == 0) := by
  decide

private lemma fin2_erase0_check :
    (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
  decide

private lemma green0Nat_zero_val :
    green0Nat 0 0 0 = (106067118693367229 : ℤ) := by
  rfl

private lemma green0FCC_zero_val :
    green0FCC 0 = (106067118693367229 : ℝ) / (86145268976807040 : ℝ) := by
  unfold green0FCC greenDenom
  have h0 : ((0 : FCC12).1 0).val = 0 ∧ ((0 : FCC12).1 1).val = 0 ∧ ((0 : FCC12).1 2).val = 0 := by
    exact ⟨rfl, rfl, rfl⟩
  rw [h0.1, h0.2.1, h0.2.2, green0Nat_zero_val]
  norm_num

private lemma green0FCC_zero_pos : 0 < green0FCC 0 := by
  rw [green0FCC_zero_val]
  norm_num

/-! ## §1 Maxwell's Demon Complete Szilard-Landauer Cycle & Clean-Crystal Sorters (`CRY-116`) -/

/-- Product probability distribution `(p_S ⊗ p_M)(s, m) = p_S(s) * p_M(m)`. -/
def prodDist {S M : Type*} (pS : S → ℝ) (pM : M → ℝ) (p : S × M) : ℝ :=
  pS p.1 * pM p.2

/-- Mutual information `I(S : M) = H(p_S) + H(p_M) - H(ρ_{SM})` of a bipartite distribution. -/
noncomputable def mutualInfo {S M : Type*} [Fintype S] [Fintype M] (ρ : S × M → ℝ) : ℝ :=
  shannonEntropy (marginalL ρ) + shannonEntropy (marginalR ρ) - shannonEntropy ρ

/-- Conditional Shannon entropy `H(S | M) = H(ρ_{SM}) - H(p_M)`. -/
noncomputable def condEntropyL {S M : Type*} [Fintype S] [Fintype M] (ρ : S × M → ℝ) : ℝ :=
  shannonEntropy ρ - shannonEntropy (marginalR ρ)

/-- Helmholtz free energy `F(p, E, β) = ⟨E⟩_p - (1 / β) H(p)`. -/
noncomputable def helmholtzF {S : Type*} [Fintype S] (p E : S → ℝ) (β : ℝ) : ℝ :=
  meanEnergy p E - (1 / β) * shannonEntropy p

/-- Reversible `Cl(10)` demon sorting permutation on `Fin 32 × Bool` (`Part4.cl10DemonSort`). -/
def cl10DemonSortPerm : Equiv.Perm (Fin 32 × Bool) where
  toFun := cl10DemonSort
  invFun := cl10DemonSort
  left_inv := cl10DemonSort_invol_check
  right_inv := cl10DemonSort_invol_check

/-- Reversible `FCC12` demon sorting permutation on `FCC12 × Bool` (`Part4.fccDemonSort`/`Unsort`). -/
def fccDemonSortPerm : Equiv.Perm (FCC12 × Bool) where
  toFun := fccDemonSort
  invFun := fccDemonUnsort
  left_inv p := by
    rcases p with ⟨x, b⟩
    have hpar : (((x + fccShiftVec 0).1 0).val % 2 == 0) = !((x.1 0).val % 2 == 0) := by
      simpa [fccShiftVec, fccShifts0_0_check] using zmod12_add1_parity_check (x.1 0)
    dsimp only [fccDemonSort, fccDemonUnsort]
    cases b <;> cases hx : ((x.1 0).val % 2 == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hpar, hx, Bool.not_false, Bool.not_true,
        add_sub_cancel_right]
  right_inv p := by
    rcases p with ⟨x, b⟩
    have hpar : (((x - fccShiftVec 0).1 0).val % 2 == 0) = !((x.1 0).val % 2 == 0) := by
      simpa [fccShiftVec, fccShifts0_0_check] using zmod12_sub1_parity_check (x.1 0)
    dsimp only [fccDemonSort, fccDemonUnsort]
    cases b <;> cases hx : ((x.1 0).val % 2 == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hpar, hx, Bool.not_false, Bool.not_true,
        sub_add_cancel]

/-- Reversible `1`-bit Szilard measurement copy `(s, m) ↦ (s, xor s m)` on `Bool × Bool`. -/
def boolDemonCopyPerm : Equiv.Perm (Bool × Bool) where
  toFun p := (p.1, xor p.1 p.2)
  invFun p := (p.1, xor p.1 p.2)
  left_inv p := by rcases p with ⟨s, m⟩; cases s <;> cases m <;> rfl
  right_inv p := by rcases p with ⟨s, m⟩; cases s <;> cases m <;> rfl

/-- Reversible `4`-bit `Even32` (`copy1`) Szilard measurement copy via `copy1EvenEquiv`. -/
def even32DemonCopyPerm : Equiv.Perm (Even32 × Even32) where
  toFun p := (p.1, copy1EvenEquiv (copy1EvenEquiv.symm p.1 + copy1EvenEquiv.symm p.2))
  invFun p := (p.1, copy1EvenEquiv (copy1EvenEquiv.symm p.2 - copy1EvenEquiv.symm p.1))
  left_inv p := by
    rcases p with ⟨e, m⟩
    ext <;> simp [add_sub_cancel_left]
  right_inv p := by
    rcases p with ⟨e, m⟩
    ext <;> simp [add_sub_cancel]

/-- Reversible `FCC12` (`864`-site) Szilard measurement copy `(x, m) ↦ (x, x + m)`. -/
def fccDemonCopyPerm : Equiv.Perm (FCC12 × FCC12) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by rcases p with ⟨x, m⟩; simp [add_sub_cancel_left]
  right_inv p := by rcases p with ⟨x, m⟩; simp [add_sub_cancel]

/-- Reversible `n`-state Szilard measurement copy `(i, m) ↦ (i, i + m)` on `Fin n × Fin n`. -/
def finDemonCopyPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n × Fin n) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by rcases p with ⟨i, m⟩; exact Prod.ext rfl (add_sub_cancel_left i m)
  right_inv p := by rcases p with ⟨i, m⟩; exact Prod.ext rfl (add_sub_cancel i m)

private lemma nonempty_of_isProbDist {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbDist p) :
    Nonempty S := by
  by_contra hne
  have h0 : ∑ s : S, p s = 0 := Finset.sum_eq_zero fun s _ => absurd ⟨s⟩ hne
  linarith [hp.2]

private lemma shannonEntropy_eq_neg_sum_local {S : Type*} [Fintype S] (p : S → ℝ) :
    shannonEntropy p = -∑ s : S, p s * Real.log (p s) := by
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Real.negMulLog, neg_mul]

private lemma shannonEntropy_pure_local {S : Type*} [Fintype S] [DecidableEq S] (s₀ : S) :
    IsProbDist (Pi.single s₀ (1 : ℝ)) ∧ shannonEntropy (Pi.single s₀ (1 : ℝ)) = 0 := by
  refine ⟨⟨fun s => ?_, ?_⟩, ?_⟩
  · by_cases hs : s = s₀
    · subst hs; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hs]
  · rw [Finset.sum_eq_single s₀]
    · simp [Pi.single_eq_same]
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  · unfold shannonEntropy
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s = s₀
    · subst hs; simp [Pi.single_eq_same, Real.negMulLog]
    · simp [Pi.single_eq_of_ne hs, Real.negMulLog]

private lemma shannonEntropy_uniform_local {S : Type*} [Fintype S] [Nonempty S] :
    IsProbDist (fun _ : S => (1 : ℝ) / Fintype.card S) ∧
    shannonEntropy (fun _ : S => (1 : ℝ) / Fintype.card S) = Real.log (Fintype.card S : ℝ) := by
  have hcpos : (0 : ℝ) < (Fintype.card S : ℝ) := by positivity
  refine ⟨⟨fun _ => by positivity, ?_⟩, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcpos.ne']
  · unfold shannonEntropy
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp [hcpos.ne']

private lemma shannonEntropy_uniform_of_card {S : Type*} [Fintype S] [Nonempty S] {N : ℕ}
    (hcard : Fintype.card S = N) :
    IsProbDist (fun _ : S => (1 : ℝ) / (N : ℝ)) ∧
    shannonEntropy (fun _ : S => (1 : ℝ) / (N : ℝ)) = Real.log (N : ℝ) := by
  obtain ⟨hp, hH⟩ := shannonEntropy_uniform_local (S := S)
  rw [hcard] at hp hH
  exact ⟨hp, hH⟩

private lemma prodDist_isProbDist {S M : Type*} [Fintype S] [Fintype M]
    {pS : S → ℝ} {pM : M → ℝ} (hpS : IsProbDist pS) (hpM : IsProbDist pM) :
    IsProbDist (prodDist pS pM) ∧ marginalL (prodDist pS pM) = pS ∧ marginalR (prodDist pS pM) = pM := by
  refine ⟨⟨fun p => mul_nonneg (hpS.1 p.1) (hpM.1 p.2), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [prodDist, ← Finset.mul_sum, hpM.2, mul_one]
    exact hpS.2
  · ext s
    simp only [marginalL, prodDist, ← Finset.mul_sum, hpM.2, mul_one]
  · ext m
    simp only [marginalR, prodDist, ← Finset.sum_mul, hpS.2, one_mul]

private lemma marginal_isProbDist_local {S M : Type*} [Fintype S] [Fintype M]
    {ρ : S × M → ℝ} (hρ : IsProbDist ρ) :
    IsProbDist (marginalL ρ) ∧ IsProbDist (marginalR ρ) := by
  refine ⟨⟨fun s => Finset.sum_nonneg fun m _ => hρ.1 (s, m), ?_⟩,
          ⟨fun m => Finset.sum_nonneg fun s _ => hρ.1 (s, m), ?_⟩⟩
  · simpa [marginalL, ← Fintype.sum_prod_type] using hρ.2
  · rw [show (∑ m : M, marginalR ρ m) = ∑ s : S, ∑ m : M, ρ (s, m) from by
        unfold marginalR; exact Finset.sum_comm]
    simpa [← Fintype.sum_prod_type] using hρ.2

private lemma permMatrix5_mulVec_apply {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (ρ : α → ℝ) (i : α) :
    (permMatrix5 σ *ᵥ ρ) i = ρ (σ.symm i) := by
  simp only [Matrix.mulVec, dotProduct, permMatrix5, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · rw [σ.apply_symm_apply i]
    simp
  · intro j _ hj
    have hne : i ≠ σ j := fun h => hj (σ.symm_apply_eq.mpr h).symm
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma permMatrix5_preserves_entropy {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {ρ : α → ℝ} (hρ : IsProbDist ρ) :
    IsProbDist (permMatrix5 σ *ᵥ ρ) ∧ shannonEntropy (permMatrix5 σ *ᵥ ρ) = shannonEntropy ρ := by
  have hfun : (permMatrix5 σ *ᵥ ρ) = fun i => ρ (σ.symm i) :=
    funext (permMatrix5_mulVec_apply σ ρ)
  rw [hfun]
  refine ⟨⟨fun i => hρ.1 (σ.symm i), ?_⟩, ?_⟩
  · rw [Fintype.sum_equiv σ.symm (fun i => ρ (σ.symm i)) ρ (fun _ => rfl)]
    exact hρ.2
  · unfold shannonEntropy
    exact Fintype.sum_equiv σ.symm (fun i => Real.negMulLog (ρ (σ.symm i)))
      (fun x => Real.negMulLog (ρ x)) (fun _ => rfl)

private lemma mutualInfo_eq_klDiv {S M : Type*} [Fintype S] [Fintype M]
    (ρ : S × M → ℝ) (hρ : IsProbDist ρ) :
    mutualInfo ρ = klDiv ρ (prodDist (marginalL ρ) (marginalR ρ)) := by
  let pS := marginalL ρ
  let pM := marginalR ρ
  have hpt : ∀ (s : S) (m : M),
      ρ (s, m) * Real.log (ρ (s, m) / (pS s * pM m)) =
        ρ (s, m) * Real.log (ρ (s, m)) - ρ (s, m) * Real.log (pS s) - ρ (s, m) * Real.log (pM m) := by
    intro s m
    rcases (hρ.1 (s, m)).eq_or_lt with hr0 | hrpos
    · rw [← hr0]; simp
    · have hpS_pos : 0 < pS s :=
        lt_of_lt_of_le hrpos (Finset.single_le_sum (fun m' _ => hρ.1 (s, m')) (Finset.mem_univ m))
      have hpM_pos : 0 < pM m :=
        lt_of_lt_of_le hrpos (Finset.single_le_sum (fun s' _ => hρ.1 (s', m)) (Finset.mem_univ s))
      rw [Real.log_div hrpos.ne' (mul_pos hpS_pos hpM_pos).ne',
        Real.log_mul hpS_pos.ne' hpM_pos.ne']
      ring
  have h1 : (∑ s : S, ∑ m : M, ρ (s, m) * Real.log (ρ (s, m))) = -shannonEntropy ρ := by
    rw [← Fintype.sum_prod_type (fun p : S × M => ρ p * Real.log (ρ p)),
      shannonEntropy_eq_neg_sum_local ρ, neg_neg]
  have h2 : (∑ s : S, ∑ m : M, ρ (s, m) * Real.log (pS s)) = -shannonEntropy pS := by
    simp_rw [← Finset.sum_mul]
    change (∑ s : S, pS s * Real.log (pS s)) = -shannonEntropy pS
    rw [shannonEntropy_eq_neg_sum_local pS, neg_neg]
  have h3 : (∑ s : S, ∑ m : M, ρ (s, m) * Real.log (pM m)) = -shannonEntropy pM := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    change (∑ m : M, pM m * Real.log (pM m)) = -shannonEntropy pM
    rw [shannonEntropy_eq_neg_sum_local pM, neg_neg]
  have hkl : klDiv ρ (prodDist pS pM) =
      (∑ s : S, ∑ m : M, ρ (s, m) * Real.log (ρ (s, m))) -
      (∑ s : S, ∑ m : M, ρ (s, m) * Real.log (pS s)) -
      (∑ s : S, ∑ m : M, ρ (s, m) * Real.log (pM m)) := by
    unfold klDiv prodDist
    rw [Fintype.sum_prod_type (fun p : S × M => ρ p * Real.log (ρ p / (pS p.1 * pM p.2)))]
    simp_rw [hpt, Finset.sum_sub_distrib]
  rw [hkl, h1, h2, h3]
  unfold mutualInfo
  dsimp only [pS, pM]
  ring

private lemma mutualInfo_eq_zero_iff {S M : Type*} [Fintype S] [Fintype M]
    (ρ : S × M → ℝ) (hρ : IsProbDist ρ) :
    mutualInfo ρ = 0 ↔ ∀ s m, ρ (s, m) = marginalL ρ s * marginalR ρ m := by
  let pS := marginalL ρ
  let pM := marginalR ρ
  obtain ⟨hpS, hpM⟩ := marginal_isProbDist_local hρ
  have hkl_eq := mutualInfo_eq_klDiv ρ hρ
  constructor
  · intro hmi0
    let term : S → M → ℝ := fun s m =>
      if 0 < pS s ∧ 0 < pM m then
        ρ (s, m) * Real.log (ρ (s, m) / (pS s * pM m)) - (ρ (s, m) - pS s * pM m)
      else 0
    have hbd0 : ∀ s m, ¬ (0 < pS s ∧ 0 < pM m) → ρ (s, m) = 0 ∧ pS s * pM m = 0 := by
      intro s m hnot
      have hzero : pS s = 0 ∨ pM m = 0 := by
        rcases not_and_or.mp hnot with hs | hm
        · exact Or.inl (le_antisymm (not_lt.mp hs) (hpS.1 s))
        · exact Or.inr (le_antisymm (not_lt.mp hm) (hpM.1 m))
      rcases hzero with hs0 | hm0
      · have hle : ρ (s, m) ≤ pS s :=
          Finset.single_le_sum (fun m' _ => hρ.1 (s, m')) (Finset.mem_univ m)
        exact ⟨le_antisymm (by linarith [hρ.1 (s, m)]) (hρ.1 (s, m)), by rw [hs0, zero_mul]⟩
      · have hle : ρ (s, m) ≤ pM m :=
          Finset.single_le_sum (fun s' _ => hρ.1 (s', m)) (Finset.mem_univ s)
        exact ⟨le_antisymm (by linarith [hρ.1 (s, m)]) (hρ.1 (s, m)), by rw [hm0, mul_zero]⟩
    have hterm_nn : ∀ s m, 0 ≤ term s m := by
      intro s m
      dsimp only [term]
      split_ifs with hpos
      · have hq_pos : 0 < pS s * pM m := mul_pos hpos.1 hpos.2
        have hineq := Real.self_sub_one_le_mul_log (div_nonneg (hρ.1 (s, m)) hq_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hineq hq_pos.le
        have hL : (pS s * pM m) * (ρ (s, m) / (pS s * pM m) - 1) = ρ (s, m) - pS s * pM m := by
          rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne', mul_one]
        have hR : (pS s * pM m) * (ρ (s, m) / (pS s * pM m) * Real.log (ρ (s, m) / (pS s * pM m))) =
            ρ (s, m) * Real.log (ρ (s, m) / (pS s * pM m)) := by
          rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
        rw [hL, hR] at hmul
        linarith
      · exact le_rfl
    have hterm_eq : ∀ s m, term s m =
        ρ (s, m) * Real.log (ρ (s, m) / (pS s * pM m)) - (ρ (s, m) - pS s * pM m) := by
      intro s m
      dsimp only [term]
      split_ifs with hpos
      · rfl
      · obtain ⟨hr0, hq0⟩ := hbd0 s m hpos
        rw [hr0, hq0]
        simp
    have hkl_sum : (∑ s : S, ∑ m : M, ρ (s, m) * Real.log (ρ (s, m) / (pS s * pM m))) =
        klDiv ρ (prodDist pS pM) := by
      unfold klDiv prodDist
      exact (Fintype.sum_prod_type (fun p : S × M => ρ p * Real.log (ρ p / (pS p.1 * pM p.2)))).symm
    have hp_prod : (∑ s : S, ∑ m : M, pS s * pM m) = 1 := by
      have hpS2 : (∑ s : S, pS s) = 1 := hpS.2
      have hpM2 : (∑ m : M, pM m) = 1 := hpM.2
      calc ∑ s : S, ∑ m : M, pS s * pM m
          = ∑ s : S, pS s * ∑ m : M, pM m :=
              Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ s : S, pS s * 1 := by simp only [hpM2]
        _ = 1 := by simp only [mul_one, hpS2]
    have hrho_sum : (∑ s : S, ∑ m : M, ρ (s, m)) = 1 := by
      rw [← Fintype.sum_prod_type (fun p : S × M => ρ p)]
      exact hρ.2
    have hdiff0 : (∑ s : S, ∑ m : M, (ρ (s, m) - pS s * pM m)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hrho_sum, hp_prod, sub_self]
    have hsum0 : ∑ s : S, ∑ m : M, term s m = 0 := by
      have hsplit : (∑ s : S, ∑ m : M, term s m) =
          (∑ s : S, ∑ m : M, ρ (s, m) * Real.log (ρ (s, m) / (pS s * pM m))) -
            (∑ s : S, ∑ m : M, (ρ (s, m) - pS s * pM m)) := by
        simp_rw [hterm_eq, Finset.sum_sub_distrib]
      rw [hsplit, hkl_sum, ← hkl_eq, hmi0, hdiff0, sub_zero]
    have hall0 : ∀ s : S, ∀ m : M, term s m = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ =>
        Finset.sum_nonneg fun m _ => hterm_nn s m)).mp hsum0
      intro s m
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ => hterm_nn s m')).mp
        (h1 s (Finset.mem_univ s)) m (Finset.mem_univ m)
    intro s m
    by_cases hpos : 0 < pS s ∧ 0 < pM m
    · have hq_pos : 0 < pS s * pM m := mul_pos hpos.1 hpos.2
      have hts0 := hall0 s m
      dsimp only [term] at hts0
      simp only [hpos, and_self, ↓reduceIte] at hts0
      by_contra hne
      have hdiv_ne : ρ (s, m) / (pS s * pM m) ≠ 1 :=
        fun h1 => hne ((div_eq_one_iff_eq hq_pos.ne').mp h1)
      have hlt := Real.self_sub_one_lt_mul_log (div_nonneg (hρ.1 (s, m)) hq_pos.le) hdiv_ne
      have hmul := mul_lt_mul_of_pos_left hlt hq_pos
      have hL : (pS s * pM m) * (ρ (s, m) / (pS s * pM m) - 1) = ρ (s, m) - pS s * pM m := by
        rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne', mul_one]
      have hR : (pS s * pM m) * (ρ (s, m) / (pS s * pM m) * Real.log (ρ (s, m) / (pS s * pM m))) =
          ρ (s, m) * Real.log (ρ (s, m) / (pS s * pM m)) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
      rw [hL, hR] at hmul
      linarith
    · obtain ⟨hr0, hq0⟩ := hbd0 s m hpos
      rw [hr0, hq0]
  · intro hind
    rw [hkl_eq]
    unfold klDiv prodDist
    refine Finset.sum_eq_zero fun p _ => ?_
    have heq : ρ p = pS p.1 * pM p.2 := hind p.1 p.2
    rcases (hρ.1 p).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [← heq, div_self hpos.ne', Real.log_one, mul_zero]

private lemma condEntropy_bounds {S M : Type*} [Fintype S] [Fintype M]
    (ρ : S × M → ℝ) (hρ : IsProbDist ρ) :
    condEntropyL ρ = shannonEntropy (marginalL ρ) - mutualInfo ρ ∧
    0 ≤ condEntropyL ρ ∧
    0 ≤ shannonEntropy ρ - shannonEntropy (marginalL ρ) ∧
    mutualInfo ρ ≤ shannonEntropy (marginalR ρ) ∧
    mutualInfo ρ ≤ shannonEntropy (marginalL ρ) := by
  let pS := marginalL ρ
  let pM := marginalR ρ
  have hHL_le : shannonEntropy (marginalL ρ) ≤ shannonEntropy ρ := by
    have hpt : ∀ s : S, Real.negMulLog (pS s) ≤ ∑ m : M, Real.negMulLog (ρ (s, m)) := by
      intro s
      have hterm : ∀ m : M, -(ρ (s, m) * Real.log (pS s)) ≤ Real.negMulLog (ρ (s, m)) := by
        intro m
        rcases (hρ.1 (s, m)).eq_or_lt with hr0 | hrpos
        · rw [← hr0, zero_mul, neg_zero, Real.negMulLog_zero]
        · have hle : ρ (s, m) ≤ pS s :=
            Finset.single_le_sum (fun m' _ => hρ.1 (s, m')) (Finset.mem_univ m)
          have hlog : Real.log (ρ (s, m)) ≤ Real.log (pS s) := Real.log_le_log hrpos hle
          have hmul := mul_le_mul_of_nonneg_left hlog hrpos.le
          rw [Real.negMulLog]
          linarith
      have hsum_lhs : (∑ m : M, -(ρ (s, m) * Real.log (pS s))) = Real.negMulLog (pS s) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        change -(pS s * Real.log (pS s)) = Real.negMulLog (pS s)
        simp [Real.negMulLog, neg_mul]
      rw [← hsum_lhs]
      exact Finset.sum_le_sum fun m _ => hterm m
    calc shannonEntropy (marginalL ρ)
        = ∑ s : S, Real.negMulLog (pS s) := rfl
      _ ≤ ∑ s : S, ∑ m : M, Real.negMulLog (ρ (s, m)) := Finset.sum_le_sum fun s _ => hpt s
      _ = shannonEntropy ρ := (Fintype.sum_prod_type (fun p : S × M => Real.negMulLog (ρ p))).symm
  have hHR_le : shannonEntropy (marginalR ρ) ≤ shannonEntropy ρ := by
    have hpt : ∀ m : M, Real.negMulLog (pM m) ≤ ∑ s : S, Real.negMulLog (ρ (s, m)) := by
      intro m
      have hterm : ∀ s : S, -(ρ (s, m) * Real.log (pM m)) ≤ Real.negMulLog (ρ (s, m)) := by
        intro s
        rcases (hρ.1 (s, m)).eq_or_lt with hr0 | hrpos
        · rw [← hr0, zero_mul, neg_zero, Real.negMulLog_zero]
        · have hle : ρ (s, m) ≤ pM m :=
            Finset.single_le_sum (fun s' _ => hρ.1 (s', m)) (Finset.mem_univ s)
          have hlog : Real.log (ρ (s, m)) ≤ Real.log (pM m) := Real.log_le_log hrpos hle
          have hmul := mul_le_mul_of_nonneg_left hlog hrpos.le
          rw [Real.negMulLog]
          linarith
      have hsum_lhs : (∑ s : S, -(ρ (s, m) * Real.log (pM m))) = Real.negMulLog (pM m) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        change -(pM m * Real.log (pM m)) = Real.negMulLog (pM m)
        simp [Real.negMulLog, neg_mul]
      rw [← hsum_lhs]
      exact Finset.sum_le_sum fun s _ => hterm s
    calc shannonEntropy (marginalR ρ)
        = ∑ m : M, Real.negMulLog (pM m) := rfl
      _ ≤ ∑ m : M, ∑ s : S, Real.negMulLog (ρ (s, m)) := Finset.sum_le_sum fun m _ => hpt m
      _ = ∑ s : S, ∑ m : M, Real.negMulLog (ρ (s, m)) := Finset.sum_comm
      _ = shannonEntropy ρ := (Fintype.sum_prod_type (fun p : S × M => Real.negMulLog (ρ p))).symm
  have hcond_eq : condEntropyL ρ = shannonEntropy (marginalL ρ) - mutualInfo ρ := by
    unfold condEntropyL mutualInfo; ring
  have hcond_nn : 0 ≤ condEntropyL ρ := by unfold condEntropyL; linarith
  have hdiffL_nn : 0 ≤ shannonEntropy ρ - shannonEntropy (marginalL ρ) := by linarith
  have hmi_le_R : mutualInfo ρ ≤ shannonEntropy (marginalR ρ) := by
    unfold mutualInfo; linarith
  have hmi_le_L : mutualInfo ρ ≤ shannonEntropy (marginalL ρ) := by
    unfold mutualInfo; linarith
  exact ⟨hcond_eq, hcond_nn, hdiffL_nn, hmi_le_R, hmi_le_L⟩

private lemma mutualInfo_laws {S M : Type} [Fintype S] [Fintype M]
    (ρ : S × M → ℝ) (hρ : IsProbDist ρ) :
    mutualInfo ρ = klDiv ρ (prodDist (marginalL ρ) (marginalR ρ)) ∧
    0 ≤ mutualInfo ρ ∧
    (mutualInfo ρ = 0 ↔ ∀ s m, ρ (s, m) = marginalL ρ s * marginalR ρ m) ∧
    condEntropyL ρ = shannonEntropy (marginalL ρ) - mutualInfo ρ ∧
    0 ≤ condEntropyL ρ ∧
    0 ≤ shannonEntropy ρ - shannonEntropy (marginalL ρ) ∧
    mutualInfo ρ ≤ shannonEntropy (marginalR ρ) ∧
    mutualInfo ρ ≤ shannonEntropy (marginalL ρ) := by
  have hsub := CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics.2.2.1 ρ hρ
  have hmi_nn : 0 ≤ mutualInfo ρ := by unfold mutualInfo; linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := condEntropy_bounds ρ hρ
  exact ⟨mutualInfo_eq_klDiv ρ hρ, hmi_nn, mutualInfo_eq_zero_iff ρ hρ, h1, h2, h3, h4, h5⟩

private lemma demon_cycle_general {S M B : Type} [Fintype S] [Fintype M] [Fintype B]
    [DecidableEq S] [DecidableEq M] [Nonempty B]
    (pS0 : S → ℝ) (hpS0 : IsProbDist pS0) (m0 : M) (E_B : B → ℝ) (β : ℝ) (hβ : 0 < β)
    (σ : Equiv.Perm (S × M)) :
    let pM0 : M → ℝ := Pi.single m0 (1 : ℝ)
    let ρ_SM0 : S × M → ℝ := prodDist pS0 pM0
    let ρ_SM1 : S × M → ℝ := permMatrix5 σ *ᵥ ρ_SM0
    let pS1 := marginalL ρ_SM1
    let pM1 := marginalR ρ_SM1
    let I_SM1 := mutualInfo ρ_SM1
    IsProbDist pM0 ∧ shannonEntropy pM0 = 0 ∧
    IsProbDist ρ_SM0 ∧ shannonEntropy ρ_SM0 = shannonEntropy pS0 ∧
    IsProbDist ρ_SM1 ∧ shannonEntropy ρ_SM1 = shannonEntropy pS0 ∧
    0 ≤ I_SM1 ∧ I_SM1 ≤ shannonEntropy pM1 ∧
    condEntropyL ρ_SM1 = shannonEntropy pS1 - I_SM1 ∧
    shannonEntropy pS0 - condEntropyL ρ_SM1 = shannonEntropy pM1 ∧
    shannonEntropy pS0 - shannonEntropy pS1 = shannonEntropy pM1 - I_SM1 ∧
    (pS1 = pS0 → I_SM1 = shannonEntropy pM1 ∧ condEntropyL ρ_SM1 = shannonEntropy pS0 - I_SM1) ∧
    (∀ Ω₂ : (S × M) × B → ℝ, IsProbDist Ω₂ →
      shannonEntropy (prodDist ρ_SM1 (gibbsDist E_B β)) ≤ shannonEntropy Ω₂ →
      marginalL Ω₂ = prodDist pS0 pM1 →
      let Q_in2 := -(meanEnergy (marginalR Ω₂) E_B - meanEnergy (gibbsDist E_B β) E_B)
      Q_in2 ≤ (1 / β) * shannonEntropy pM1 ∧
      ∀ ρ_MB1 : M × B → ℝ, IsProbDist ρ_MB1 →
        shannonEntropy (prodDist pM1 (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
        marginalL ρ_MB1 = pM0 →
        let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
        (1 / β) * shannonEntropy pM1 ≤ Q_erase ∧
        Q_in2 - Q_erase ≤ 0 ∧
        (Q_in2 - Q_erase = 0 ↔ Q_in2 = (1 / β) * shannonEntropy pM1 ∧ Q_erase = (1 / β) * shannonEntropy pM1)) ∧
    (∀ (W_ext : ℝ) (ρ_MB1 : M × B → ℝ),
      W_ext ≤ (1 / β) * I_SM1 →
      IsProbDist ρ_MB1 →
      shannonEntropy (prodDist pM1 (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
      marginalL ρ_MB1 = pM0 →
      let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
      (1 / β) * I_SM1 ≤ (1 / β) * shannonEntropy pM1 ∧
      (1 / β) * shannonEntropy pM1 ≤ Q_erase ∧
      W_ext - Q_erase ≤ 0 ∧
      (W_ext - Q_erase = 0 ↔
        W_ext = (1 / β) * I_SM1 ∧ Q_erase = (1 / β) * shannonEntropy pM1 ∧ I_SM1 = shannonEntropy pM1)) := by
  intro pM0 ρ_SM0 ρ_SM1 pS1 pM1 I_SM1
  have : Nonempty S := nonempty_of_isProbDist hpS0
  have : Nonempty M := ⟨m0⟩
  have hB5 := CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics
  obtain ⟨hpM0, hHM0⟩ := shannonEntropy_pure_local m0
  obtain ⟨hρ0P, _, _⟩ := prodDist_isProbDist hpS0 hpM0
  have hH_prod0 : shannonEntropy ρ_SM0 = shannonEntropy pS0 := by
    have h1 := hB5.2.1.1.2 (fun _ => 0) (fun _ => 0) pS0 pM0 β
    have hprod_eq : ρ_SM0 = fun p : S × M => pS0 p.1 * pM0 p.2 := by ext p; rfl
    rw [hprod_eq, h1.2.2 hpS0 hpM0, hHM0, add_zero]
  obtain ⟨hρ1P, hH1⟩ := permMatrix5_preserves_entropy σ hρ0P
  rw [hH_prod0] at hH1
  obtain ⟨_, hmi_nn, _, hcond_eq, _, _, hmi_le_R, _⟩ := mutualInfo_laws ρ_SM1 hρ1P
  have hp1_m := marginal_isProbDist_local hρ1P
  have hcond_drop : shannonEntropy pS0 - condEntropyL ρ_SM1 = shannonEntropy pM1 := by
    unfold condEntropyL; rw [hH1]; ring
  have hmarg_drop : shannonEntropy pS0 - shannonEntropy pS1 = shannonEntropy pM1 - I_SM1 := by
    dsimp only [I_SM1, pS1, pM1]
    unfold mutualInfo
    linarith [hH1]
  have hnd : pS1 = pS0 → I_SM1 = shannonEntropy pM1 ∧ condEntropyL ρ_SM1 = shannonEntropy pS0 - I_SM1 := by
    intro hpeq
    have hmi : I_SM1 = shannonEntropy pM1 := by
      dsimp only [I_SM1, pM1]
      unfold mutualInfo
      change shannonEntropy pS1 + shannonEntropy pM1 - shannonEntropy ρ_SM1 = shannonEntropy pM1
      rw [hpeq, hH1]; ring
    have hcond_nd : condEntropyL ρ_SM1 = shannonEntropy pS0 - I_SM1 := by
      dsimp only [I_SM1]
      rw [hcond_eq]
      exact congrArg (fun z => shannonEntropy z - mutualInfo ρ_SM1) hpeq
    exact ⟨hmi, hcond_nd⟩
  have hlrw_erase : ∀ ρ_MB1 : M × B → ℝ, IsProbDist ρ_MB1 →
      shannonEntropy (prodDist pM1 (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
      marginalL ρ_MB1 = pM0 →
      (1 / β) * shannonEntropy pM1 ≤
        meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B := by
    intro ρ_MB1 hMB1 hHMB hmL
    have hbd := hB5.2.2.2.1 pM1 E_B β ρ_MB1 hp1_m.2 hMB1 hHMB
    rw [hmL, hHM0, sub_zero] at hbd
    calc (1 / β) * shannonEntropy pM1
        ≤ (1 / β) * (β * (meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B)) :=
          mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hβ.le)
      _ = meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B := by
          field_simp [hβ.ne']
  have hstage2 : ∀ Ω₂ : (S × M) × B → ℝ, IsProbDist Ω₂ →
      shannonEntropy (prodDist ρ_SM1 (gibbsDist E_B β)) ≤ shannonEntropy Ω₂ →
      marginalL Ω₂ = prodDist pS0 pM1 →
      let Q_in2 := -(meanEnergy (marginalR Ω₂) E_B - meanEnergy (gibbsDist E_B β) E_B)
      Q_in2 ≤ (1 / β) * shannonEntropy pM1 ∧
      ∀ ρ_MB1 : M × B → ℝ, IsProbDist ρ_MB1 →
        shannonEntropy (prodDist pM1 (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
        marginalL ρ_MB1 = pM0 →
        let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
        (1 / β) * shannonEntropy pM1 ≤ Q_erase ∧
        Q_in2 - Q_erase ≤ 0 ∧
        (Q_in2 - Q_erase = 0 ↔ Q_in2 = (1 / β) * shannonEntropy pM1 ∧ Q_erase = (1 / β) * shannonEntropy pM1) := by
    intro Ω₂ hΩ2 hHΩ hmL2 Q_in2
    have hbd := hB5.2.2.2.1 ρ_SM1 E_B β Ω₂ hρ1P hΩ2 hHΩ
    have hH_prod2 : shannonEntropy (prodDist pS0 pM1) = shannonEntropy pS0 + shannonEntropy pM1 := by
      have h1 := hB5.2.1.1.2 (fun _ => 0) (fun _ => 0) pS0 pM1 β
      exact h1.2.2 hpS0 hp1_m.2
    rw [hmL2, hH_prod2, hH1] at hbd
    have hQin : Q_in2 ≤ (1 / β) * shannonEntropy pM1 := by
      have hneg : -shannonEntropy pM1 ≤
          β * (meanEnergy (marginalR Ω₂) E_B - meanEnergy (gibbsDist E_B β) E_B) := by linarith
      have hmul : (1 / β) * (-shannonEntropy pM1) ≤
          (1 / β) * (β * (meanEnergy (marginalR Ω₂) E_B - meanEnergy (gibbsDist E_B β) E_B)) :=
        mul_le_mul_of_nonneg_left hneg (one_div_nonneg.mpr hβ.le)
      have hleft : (1 / β) * (-shannonEntropy pM1) = -((1 / β) * shannonEntropy pM1) := by ring
      have hright : (1 / β) * (β * (meanEnergy (marginalR Ω₂) E_B - meanEnergy (gibbsDist E_B β) E_B)) =
          -Q_in2 := by dsimp only [Q_in2]; field_simp [hβ.ne']
      linarith
    refine ⟨hQin, fun ρ_MB1 hMB1 hHMB hmL => ?_⟩
    intro Q_erase
    have hQer := hlrw_erase ρ_MB1 hMB1 hHMB hmL
    refine ⟨hQer, by linarith, ⟨fun heq => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => by linarith⟩⟩
  refine ⟨hpM0, hHM0, hρ0P, hH_prod0, hρ1P, hH1, hmi_nn, hmi_le_R, hcond_eq, hcond_drop,
      hmarg_drop, hnd, hstage2, fun W_ext ρ_MB1 hW hMB1 hHMB hmL => ?_⟩
  intro Q_erase
  have h1β : 0 ≤ 1 / β := one_div_nonneg.mpr hβ.le
  have hI_le : (1 / β) * I_SM1 ≤ (1 / β) * shannonEntropy pM1 := mul_le_mul_of_nonneg_left hmi_le_R h1β
  have hQer := hlrw_erase ρ_MB1 hMB1 hHMB hmL
  refine ⟨hI_le, hQer, by linarith, ⟨fun heq => ?_, fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3, sub_self]⟩⟩
  have hWI : W_ext = (1 / β) * I_SM1 := by linarith
  have hQe : Q_erase = (1 / β) * shannonEntropy pM1 := by linarith
  have hIM : (1 / β) * I_SM1 = (1 / β) * shannonEntropy pM1 := by linarith
  exact ⟨hWI, hQe, mul_left_cancel₀ (one_div_ne_zero hβ.ne') hIM⟩

private lemma szilard_copy_stats {S M : Type} [Fintype S] [Fintype M]
    [DecidableEq S] [DecidableEq M]
    (pS0 : S → ℝ) (hpS0 : IsProbDist pS0) (m0 : M) (f : S ≃ M)
    (σ : Equiv.Perm (S × M))
    (h1 : ∀ p : S × M, (σ p).1 = p.1)
    (h2 : ∀ s : S, σ (s, m0) = (s, f s)) :
    let ρ_SM1 := permMatrix5 σ *ᵥ prodDist pS0 (Pi.single m0 (1 : ℝ))
    marginalL ρ_SM1 = pS0 ∧
    (∀ m : M, marginalR ρ_SM1 m = pS0 (f.symm m)) ∧
    shannonEntropy (marginalR ρ_SM1) = shannonEntropy pS0 ∧
    shannonEntropy ρ_SM1 = shannonEntropy pS0 ∧
    mutualInfo ρ_SM1 = shannonEntropy pS0 ∧
    condEntropyL ρ_SM1 = 0 := by
  intro ρ_SM1
  have : Nonempty S := nonempty_of_isProbDist hpS0
  have : Nonempty M := ⟨m0⟩
  have hσsym1 : ∀ s m, (σ.symm (s, m)).1 = s := by
    intro s m
    have h := h1 (σ.symm (s, m))
    rw [σ.apply_symm_apply] at h
    exact h.symm
  have hσsym2 : ∀ s m, (σ.symm (s, m)).2 = m0 ↔ m = f s := by
    intro s m
    constructor
    · intro hm0
      have hpair : σ.symm (s, m) = (s, m0) := Prod.ext (hσsym1 s m) hm0
      have hfw := congrArg σ hpair
      rw [σ.apply_symm_apply, h2 s] at hfw
      exact (Prod.mk.inj hfw).2
    · intro hmf
      have hpair : σ (s, m0) = (s, m) := by rw [h2 s, hmf]
      have hbw := σ.symm_apply_eq.mpr hpair.symm
      rw [hbw]
  have hpt : ∀ s m, ρ_SM1 (s, m) = if m = f s then pS0 s else 0 := by
    intro s m
    dsimp only [ρ_SM1]
    rw [permMatrix5_mulVec_apply]
    unfold prodDist
    rw [hσsym1 s m]
    by_cases hmf : m = f s
    · have hm_eq : (σ.symm (s, m)).2 = m0 := (hσsym2 s m).mpr hmf
      rw [hm_eq]
      simp [hmf]
    · have hne : (σ.symm (s, m)).2 ≠ m0 := fun hc => hmf ((hσsym2 s m).mp hc)
      simp [hmf, Pi.single_eq_of_ne hne]
  have hmL : marginalL ρ_SM1 = pS0 := by
    ext s
    unfold marginalL
    simp_rw [hpt s]
    rw [Finset.sum_eq_single (f s)]
    · simp
    · intro m _ hm; simp [hm]
    · intro hm; exact absurd (Finset.mem_univ (f s)) hm
  have hmR : ∀ m : M, marginalR ρ_SM1 m = pS0 (f.symm m) := by
    intro m
    unfold marginalR
    simp_rw [hpt]
    rw [Finset.sum_eq_single (f.symm m)]
    · rw [f.apply_symm_apply m]
      simp
    · intro s _ hs
      have hne : m ≠ f s := fun h => hs (f.symm_apply_eq.mpr h).symm
      simp [hne]
    · intro hs; exact absurd (Finset.mem_univ (f.symm m)) hs
  have hHR : shannonEntropy (marginalR ρ_SM1) = shannonEntropy pS0 := by
    unfold shannonEntropy
    simp_rw [hmR]
    exact Fintype.sum_equiv f.symm (fun m => Real.negMulLog (pS0 (f.symm m)))
      (fun s => Real.negMulLog (pS0 s)) (fun _ => rfl)
  obtain ⟨hpM0, _⟩ := shannonEntropy_pure_local m0
  obtain ⟨hρ0P, _, _⟩ := prodDist_isProbDist hpS0 hpM0
  obtain ⟨_, hH1⟩ := permMatrix5_preserves_entropy σ hρ0P
  have hH0 : shannonEntropy (prodDist pS0 (Pi.single m0 (1 : ℝ))) = shannonEntropy pS0 := by
    have hB5 := CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics
    have h1 := (hB5.2.1.1.2 (fun _ => 0) (fun _ => 0) pS0 (Pi.single m0 (1 : ℝ)) 1).2.2 hpS0 hpM0
    have hprod_eq : prodDist pS0 (Pi.single m0 (1 : ℝ)) =
        fun p : S × M => pS0 p.1 * (Pi.single m0 (1 : ℝ) : M → ℝ) p.2 := by
      ext p; rfl
    rw [hprod_eq, h1, (shannonEntropy_pure_local m0).2, add_zero]
  rw [hH0] at hH1
  have hI : mutualInfo ρ_SM1 = shannonEntropy pS0 := by
    unfold mutualInfo; rw [hmL, hHR, hH1]; ring
  have hC : condEntropyL ρ_SM1 = 0 := by
    unfold condEntropyL; rw [hH1, hHR, sub_self]
  exact ⟨hmL, hmR, hHR, hH1, hI, hC⟩

private lemma cl10_sort_cycle_stats :
    let pS0 : Fin 32 → ℝ := fun _ => (1 / 32 : ℝ)
    let ρ_SM1 := permMatrix5 cl10DemonSortPerm *ᵥ prodDist pS0 (Pi.single false (1 : ℝ))
    IsProbDist pS0 ∧
    shannonEntropy pS0 = 5 * Real.log 2 ∧
    (∀ a : Fin 32, marginalL ρ_SM1 a = if isEven32 a = true then (1 / 16 : ℝ) else 0) ∧
    (∀ b : Bool, marginalR ρ_SM1 b = (1 / 2 : ℝ)) ∧
    shannonEntropy (marginalL ρ_SM1) = 4 * Real.log 2 ∧
    shannonEntropy (marginalL ρ_SM1) = Real.log 16 ∧
    shannonEntropy (marginalR ρ_SM1) = Real.log 2 ∧
    shannonEntropy ρ_SM1 = 5 * Real.log 2 ∧
    mutualInfo ρ_SM1 = 0 ∧
    shannonEntropy pS0 - shannonEntropy (marginalL ρ_SM1) = Real.log 2 := by
  intro pS0 ρ_SM1
  obtain ⟨hpS0, hHS0⟩ := shannonEntropy_uniform_of_card (Fintype.card_fin 32)
  norm_num at hpS0 hHS0
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hHS0' : shannonEntropy pS0 = 5 * Real.log 2 := by
    rw [hHS0, hlog32]
  have htf : (true : Bool) ≠ false := by decide
  have hpt : ∀ (a : Fin 32) (b : Bool),
      ρ_SM1 (a, b) = if isEven32 a = true then (1 / 32 : ℝ) else 0 := by
    intro a b
    dsimp only [ρ_SM1]
    rw [permMatrix5_mulVec_apply]
    change (prodDist pS0 (Pi.single false (1 : ℝ))) (cl10DemonSort (a, b)) = _
    unfold prodDist
    dsimp only [pS0]
    have hsnd : (cl10DemonSort (a, b)).2 = !(isEven32 a) := by
      unfold cl10DemonSort
      cases hb : b <;> cases he : isEven32 a <;> simp
    rw [hsnd]
    cases he : isEven32 a
    · simp only [Bool.not_false, Pi.single_eq_of_ne htf, mul_zero, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.not_true, Pi.single_eq_same, mul_one, ↓reduceIte]
  have hmL : ∀ a : Fin 32, marginalL ρ_SM1 a = if isEven32 a = true then (1 / 16 : ℝ) else 0 := by
    intro a
    unfold marginalL
    rw [Fintype.sum_bool, hpt a false, hpt a true]
    cases isEven32 a <;> norm_num
  have hmR : ∀ b : Bool, marginalR ρ_SM1 b = (1 / 2 : ℝ) := by
    intro b
    unfold marginalR
    simp_rw [hpt _ b, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      fin32_isEven_card_check, nsmul_eq_mul]
    norm_num
  have h16_nml : (16 : ℝ) * Real.negMulLog (1 / 16 : ℝ) = Real.log 16 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    field_simp
  have hHL16 : shannonEntropy (marginalL ρ_SM1) = Real.log 16 := by
    unfold shannonEntropy
    simp_rw [hmL]
    have hterm : ∀ a : Fin 32,
        Real.negMulLog (if isEven32 a = true then (1 / 16 : ℝ) else 0) =
          if isEven32 a = true then Real.negMulLog (1 / 16 : ℝ) else 0 := by
      intro a; split_ifs <;> simp [Real.negMulLog_zero]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      fin32_isEven_card_check, nsmul_eq_mul]
    push_cast
    exact h16_nml
  have hHR : shannonEntropy (marginalR ρ_SM1) = Real.log 2 := by
    unfold shannonEntropy
    rw [Fintype.sum_bool, hmR false, hmR true]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp
    ring
  obtain ⟨hpM0, hHM0⟩ := shannonEntropy_pure_local (false : Bool)
  obtain ⟨hρ0P, _, _⟩ := prodDist_isProbDist hpS0 hpM0
  obtain ⟨_, hH1⟩ := permMatrix5_preserves_entropy cl10DemonSortPerm hρ0P
  have hH0 : shannonEntropy (prodDist pS0 (Pi.single false (1 : ℝ))) = 5 * Real.log 2 := by
    have hB5 := CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics
    have h1 := (hB5.2.1.1.2 (fun _ => 0) (fun _ => 0) pS0 (Pi.single false (1 : ℝ)) 1).2.2 hpS0 hpM0
    have hprod_eq : prodDist pS0 (Pi.single false (1 : ℝ)) =
        fun p : Fin 32 × Bool => pS0 p.1 * (Pi.single false (1 : ℝ) : Bool → ℝ) p.2 := by
      ext p; rfl
    rw [hprod_eq, h1, hHS0', hHM0, add_zero]
  rw [hH0] at hH1
  have hMI : mutualInfo ρ_SM1 = 0 := by
    unfold mutualInfo
    rw [hHL16, hlog16, hHR, hH1]
    ring
  refine ⟨hpS0, hHS0', hmL, hmR, ?_, hHL16, hHR, hH1, hMI, ?_⟩
  · rw [hHL16, hlog16]
  · rw [hHS0', hHL16, hlog16]; ring

private lemma fcc_evenX_card :
    (Finset.univ.filter fun x : FCC12 => ((x.1 0).val % 2 == 0) = true).card = 432 := by
  have hfcc_card : Fintype.card FCC12 = 864 :=
    CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
  let sTrue := Finset.univ.filter fun x : FCC12 => ((x.1 0).val % 2 == 0) = true
  let sFalse := Finset.univ.filter fun x : FCC12 => ((x.1 0).val % 2 == 0) = false
  have hpar : ∀ x : FCC12, (((x + fccShiftVec 0).1 0).val % 2 == 0) = !((x.1 0).val % 2 == 0) := by
    intro x
    simpa [fccShiftVec, fccShifts0_0_check] using zmod12_add1_parity_check (x.1 0)
  have hpar_sub : ∀ x : FCC12, (((x - fccShiftVec 0).1 0).val % 2 == 0) = !((x.1 0).val % 2 == 0) := by
    intro x
    simpa [fccShiftVec, fccShifts0_0_check] using zmod12_sub1_parity_check (x.1 0)
  have hbij : sTrue.card = sFalse.card := by
    refine Finset.card_bij (fun x _ => x + fccShiftVec 0) ?_ ?_ ?_
    · intro x hx
      simp only [sTrue, sFalse, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hpar x, hx]; rfl
    · intro x1 _ x2 _ heq
      exact add_right_cancel heq
    · intro y hy
      simp only [sTrue, sFalse, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨y - fccShiftVec 0, by rw [hpar_sub y, hy]; rfl, sub_add_cancel y (fccShiftVec 0)⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset FCC12))
    (p := fun x : FCC12 => ((x.1 0).val % 2 == 0) = true)
  have hnot : (Finset.univ.filter fun x : FCC12 => ¬ (((x.1 0).val % 2 == 0) = true)) = sFalse := by
    ext x; simp [sFalse]
  have hsum : sTrue.card + sFalse.card = 864 := by
    calc sTrue.card + sFalse.card
        = (Finset.univ.filter fun x : FCC12 => ((x.1 0).val % 2 == 0) = true).card +
            (Finset.univ.filter fun x : FCC12 => ¬ (((x.1 0).val % 2 == 0) = true)).card := by
          rw [hnot]
      _ = (Finset.univ : Finset FCC12).card := hsplit
      _ = 864 := by rw [Finset.card_univ, hfcc_card]
  have heq : 2 * sTrue.card = 2 * 432 := by linarith [hbij, hsum]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) heq

private lemma fcc_sort_cycle_stats :
    let pS0 : FCC12 → ℝ := fun _ => (1 / 864 : ℝ)
    let ρ_SM1 := permMatrix5 fccDemonSortPerm *ᵥ prodDist pS0 (Pi.single false (1 : ℝ))
    IsProbDist pS0 ∧
    shannonEntropy pS0 = Real.log 864 ∧
    (∀ x : FCC12, marginalL ρ_SM1 x = if ((x.1 0).val % 2 == 0) = true then (1 / 432 : ℝ) else 0) ∧
    (∀ b : Bool, marginalR ρ_SM1 b = (1 / 2 : ℝ)) ∧
    shannonEntropy (marginalL ρ_SM1) = Real.log 432 ∧
    shannonEntropy (marginalR ρ_SM1) = Real.log 2 ∧
    shannonEntropy ρ_SM1 = Real.log 864 ∧
    mutualInfo ρ_SM1 = 0 ∧
    shannonEntropy pS0 - shannonEntropy (marginalL ρ_SM1) = Real.log 2 := by
  intro pS0 ρ_SM1
  have hfcc_card : Fintype.card FCC12 = 864 :=
    CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
  obtain ⟨hpS0, hHS0⟩ := shannonEntropy_uniform_of_card hfcc_card
  norm_num at hpS0 hHS0
  have htf : (true : Bool) ≠ false := by decide
  have hpt : ∀ (x : FCC12) (b : Bool),
      ρ_SM1 (x, b) = if ((x.1 0).val % 2 == 0) = true then (1 / 864 : ℝ) else 0 := by
    intro x b
    dsimp only [ρ_SM1]
    rw [permMatrix5_mulVec_apply]
    change (prodDist pS0 (Pi.single false (1 : ℝ))) (fccDemonUnsort (x, b)) = _
    unfold prodDist
    dsimp only [pS0]
    have hsnd : (fccDemonUnsort (x, b)).2 = !((x.1 0).val % 2 == 0) := by
      unfold fccDemonUnsort
      cases hb : b <;> cases he : ((x.1 0).val % 2 == 0) <;> simp
    rw [hsnd]
    cases he : ((x.1 0).val % 2 == 0)
    · simp only [Bool.not_false, Pi.single_eq_of_ne htf, mul_zero, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.not_true, Pi.single_eq_same, mul_one, ↓reduceIte]
  have hmL : ∀ x : FCC12,
      marginalL ρ_SM1 x = if ((x.1 0).val % 2 == 0) = true then (1 / 432 : ℝ) else 0 := by
    intro x
    unfold marginalL
    rw [Fintype.sum_bool, hpt x false, hpt x true]
    cases ((x.1 0).val % 2 == 0) <;> norm_num
  have hmR : ∀ b : Bool, marginalR ρ_SM1 b = (1 / 2 : ℝ) := by
    intro b
    unfold marginalR
    simp_rw [hpt _ b, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      fcc_evenX_card, nsmul_eq_mul]
    norm_num
  have h432_nml : (432 : ℝ) * Real.negMulLog (1 / 432 : ℝ) = Real.log 432 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    field_simp
  have hHL : shannonEntropy (marginalL ρ_SM1) = Real.log 432 := by
    unfold shannonEntropy
    simp_rw [hmL]
    have hterm : ∀ x : FCC12,
        Real.negMulLog (if ((x.1 0).val % 2 == 0) = true then (1 / 432 : ℝ) else 0) =
          if ((x.1 0).val % 2 == 0) = true then Real.negMulLog (1 / 432 : ℝ) else 0 := by
      intro x; split_ifs <;> simp [Real.negMulLog_zero]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      fcc_evenX_card, nsmul_eq_mul]
    push_cast
    exact h432_nml
  have hHR : shannonEntropy (marginalR ρ_SM1) = Real.log 2 := by
    unfold shannonEntropy
    rw [Fintype.sum_bool, hmR false, hmR true]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp
    ring
  obtain ⟨hpM0, hHM0⟩ := shannonEntropy_pure_local (false : Bool)
  obtain ⟨hρ0P, _, _⟩ := prodDist_isProbDist hpS0 hpM0
  obtain ⟨_, hH1⟩ := permMatrix5_preserves_entropy fccDemonSortPerm hρ0P
  have hH0 : shannonEntropy (prodDist pS0 (Pi.single false (1 : ℝ))) = Real.log 864 := by
    have hB5 := CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics
    have h1 := (hB5.2.1.1.2 (fun _ => 0) (fun _ => 0) pS0 (Pi.single false (1 : ℝ)) 1).2.2 hpS0 hpM0
    have hprod_eq : prodDist pS0 (Pi.single false (1 : ℝ)) =
        fun p : FCC12 × Bool => pS0 p.1 * (Pi.single false (1 : ℝ) : Bool → ℝ) p.2 := by
      ext p; rfl
    rw [hprod_eq, h1, hHS0, hHM0, add_zero]
  rw [hH0] at hH1
  have hlog864 : Real.log 864 = Real.log 432 + Real.log 2 := by
    rw [show (864 : ℝ) = 432 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hMI : mutualInfo ρ_SM1 = 0 := by
    unfold mutualInfo
    rw [hHL, hHR, hH1, hlog864]
    ring
  refine ⟨hpS0, hHS0, hmL, hmR, hHL, hHR, hH1, hMI, ?_⟩
  rw [hHS0, hHL, hlog864]
  ring

/-- **Section Theorem 1 (`MaxwellsDemon_FullSzilardCycle_LandauerBalance_And_CrystalSort`, `CRY-116`):**
1. **Mutual Information & Helmholtz Free Energy (`Part5.klDiv` & `gibbsDist`):**
   `mutualInfo ρ = klDiv ρ (prodDist (marginalL ρ) (marginalR ρ)) ≥ 0` (vanishing iff `S` and `M`
   factorize), `condEntropyL ρ = H(S) - I(S : M) ≥ 0`, `I(S : M) ≤ H(M)`, and `helmholtzF p E β`
   is uniquely minimized by `gibbsDist E β`.
2. **Complete 3-Stage Isothermal Demon Cycle (`S_sys × M_mem × B_bath`, `β > 0`):**
   Reversible correlation/sorting `σ : Equiv.Perm (S × M)` (Stage 1), isothermal extraction
   (Stage 2), and Landauer-Reeb-Wolf memory erasure (Stage 3) enforce `W_net = W_ext - Q_erase ≤ 0`
   for EVERY cycle, with equality iff zero excess dissipation and `I = H(M_1)` (and `Part4`
   cardinality bounds `|S| ≤ |S'| * |M|`, `k ≤ |T|`).
3. **Clean-Crystal Instantiations:**
   Explicit complete Szilard-Landauer cycles on uniform `Fin n` (`log n`), `Bool` (`log 2`),
   `Even32` `copy1` (`log 16 = 4 log 2`) + `Part4.cl10DemonSort` (`Fin 32 → Even32`), and
   `FCC12` (`log 864`) + `Part4.fccDemonSort` (`864 → 432` even-`x` sites). -/
theorem MaxwellsDemon_FullSzilardCycle_LandauerBalance_And_CrystalSort :
    (∀ {S M : Type} [Fintype S] [Fintype M] (ρ : S × M → ℝ),
      IsProbDist ρ →
      mutualInfo ρ = klDiv ρ (prodDist (marginalL ρ) (marginalR ρ)) ∧
      0 ≤ mutualInfo ρ ∧
      (mutualInfo ρ = 0 ↔ ∀ s m, ρ (s, m) = marginalL ρ s * marginalR ρ m) ∧
      condEntropyL ρ = shannonEntropy (marginalL ρ) - mutualInfo ρ ∧
      0 ≤ condEntropyL ρ ∧
      mutualInfo ρ ≤ shannonEntropy (marginalR ρ)) ∧
    (∀ {S : Type} [Fintype S] [Nonempty S] (p E : S → ℝ) (β : ℝ),
      IsProbDist p → 0 < β →
      -(1 / β) * Real.log (Z_part E β) ≤ helmholtzF p E β ∧
      (helmholtzF p E β = -(1 / β) * Real.log (Z_part E β) ↔ p = gibbsDist E β)) ∧
    (∀ {S M B : Type} [Fintype S] [Fintype M] [Fintype B]
        [DecidableEq S] [DecidableEq M] [Nonempty B]
        (pS0 : S → ℝ) (m0 : M) (E_B : B → ℝ) (β : ℝ) (σ : Equiv.Perm (S × M)),
      IsProbDist pS0 → 0 < β →
      let pM0 : M → ℝ := Pi.single m0 (1 : ℝ)
      let ρ_SM1 : S × M → ℝ := permMatrix5 σ *ᵥ prodDist pS0 pM0
      let pS1 := marginalL ρ_SM1
      let pM1 := marginalR ρ_SM1
      let I_SM1 := mutualInfo ρ_SM1
      shannonEntropy pM0 = 0 ∧
      shannonEntropy ρ_SM1 = shannonEntropy pS0 ∧
      condEntropyL ρ_SM1 = shannonEntropy pS1 - I_SM1 ∧
      shannonEntropy pS0 - shannonEntropy pS1 = shannonEntropy pM1 - I_SM1 ∧
      (pS1 = pS0 → I_SM1 = shannonEntropy pM1 ∧ condEntropyL ρ_SM1 = shannonEntropy pS0 - I_SM1) ∧
      (∀ Ω₂ : (S × M) × B → ℝ, IsProbDist Ω₂ →
        shannonEntropy (prodDist ρ_SM1 (gibbsDist E_B β)) ≤ shannonEntropy Ω₂ →
        marginalL Ω₂ = prodDist pS0 pM1 →
        let Q_in2 := -(meanEnergy (marginalR Ω₂) E_B - meanEnergy (gibbsDist E_B β) E_B)
        Q_in2 ≤ (1 / β) * shannonEntropy pM1 ∧
        ∀ ρ_MB1 : M × B → ℝ, IsProbDist ρ_MB1 →
          shannonEntropy (prodDist pM1 (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
          marginalL ρ_MB1 = pM0 →
          let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
          (1 / β) * shannonEntropy pM1 ≤ Q_erase ∧
          Q_in2 - Q_erase ≤ 0 ∧
          (Q_in2 - Q_erase = 0 ↔ Q_in2 = (1 / β) * shannonEntropy pM1 ∧ Q_erase = (1 / β) * shannonEntropy pM1)) ∧
      (∀ (W_ext : ℝ) (ρ_MB1 : M × B → ℝ),
        W_ext ≤ (1 / β) * I_SM1 →
        IsProbDist ρ_MB1 →
        shannonEntropy (prodDist pM1 (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
        marginalL ρ_MB1 = pM0 →
        let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
        (1 / β) * I_SM1 ≤ (1 / β) * shannonEntropy pM1 ∧
        (1 / β) * shannonEntropy pM1 ≤ Q_erase ∧
        W_ext - Q_erase ≤ 0 ∧
        (W_ext - Q_erase = 0 ↔
          W_ext = (1 / β) * I_SM1 ∧ Q_erase = (1 / β) * shannonEntropy pM1 ∧ I_SM1 = shannonEntropy pM1))) ∧
    ((∀ {n : ℕ} {B : Type} [Fintype B] [Nonempty B] [NeZero n]
        (E_B : B → ℝ) (β : ℝ) (W_ext : ℝ) (ρ_MB1 : Fin n × B → ℝ),
        let pS0 : Fin n → ℝ := fun _ => (1 / (n : ℝ))
        let ρ_SM1 := permMatrix5 (finDemonCopyPerm n) *ᵥ prodDist pS0 (Pi.single (0 : Fin n) (1 : ℝ))
        0 < β →
        W_ext ≤ (1 / β) * Real.log (n : ℝ) →
        IsProbDist ρ_MB1 →
        shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
        marginalL ρ_MB1 = Pi.single (0 : Fin n) (1 : ℝ) →
        let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
        mutualInfo ρ_SM1 = Real.log (n : ℝ) ∧
        shannonEntropy (marginalR ρ_SM1) = Real.log (n : ℝ) ∧
        (1 / β) * Real.log (n : ℝ) ≤ Q_erase ∧
        W_ext - Q_erase ≤ 0) ∧
      (∀ {B : Type} [Fintype B] [Nonempty B] (E_B : B → ℝ) (β : ℝ) (W_ext : ℝ)
        (ρ_MB1 : Bool × B → ℝ),
        let pS0 : Bool → ℝ := fun _ => (1 / 2 : ℝ)
        let ρ_SM1 := permMatrix5 boolDemonCopyPerm *ᵥ prodDist pS0 (Pi.single false (1 : ℝ))
        0 < β → W_ext ≤ (1 / β) * Real.log 2 → IsProbDist ρ_MB1 →
        shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
        marginalL ρ_MB1 = Pi.single false (1 : ℝ) →
        let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
        mutualInfo ρ_SM1 = Real.log 2 ∧ (1 / β) * Real.log 2 ≤ Q_erase ∧ W_ext - Q_erase ≤ 0) ∧
      (Function.Injective cl10DemonSort ∧
        (∀ a : Fin 32, isEven32 (cl10DemonSort (a, false)).1 = true) ∧
        (∀ {B : Type} [Fintype B] [Nonempty B] (E_B : B → ℝ) (β : ℝ)
          (Ω₂ : (Fin 32 × Bool) × B → ℝ) (ρ_MB1 : Bool × B → ℝ),
          let pS0 : Fin 32 → ℝ := fun _ => (1 / 32 : ℝ)
          let ρ_SM1 := permMatrix5 cl10DemonSortPerm *ᵥ prodDist pS0 (Pi.single false (1 : ℝ))
          0 < β → IsProbDist Ω₂ →
          shannonEntropy (prodDist ρ_SM1 (gibbsDist E_B β)) ≤ shannonEntropy Ω₂ →
          marginalL Ω₂ = prodDist pS0 (marginalR ρ_SM1) →
          IsProbDist ρ_MB1 →
          shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
          marginalL ρ_MB1 = Pi.single false (1 : ℝ) →
          let Q_in2 := -(meanEnergy (marginalR Ω₂) E_B - meanEnergy (gibbsDist E_B β) E_B)
          let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
          shannonEntropy pS0 = 5 * Real.log 2 ∧
          shannonEntropy (marginalL ρ_SM1) = 4 * Real.log 2 ∧
          shannonEntropy (marginalL ρ_SM1) = Real.log 16 ∧
          shannonEntropy (marginalR ρ_SM1) = Real.log 2 ∧
          Q_in2 ≤ (1 / β) * Real.log 2 ∧
          (1 / β) * Real.log 2 ≤ Q_erase ∧
          Q_in2 - Q_erase ≤ 0) ∧
        (∀ {B : Type} [Fintype B] [Nonempty B] (E_B : B → ℝ) (β : ℝ) (W_ext : ℝ)
          (ρ_MB1 : Even32 × B → ℝ),
          let pS0 : Even32 → ℝ := fun _ => (1 / 16 : ℝ)
          let e0 : Even32 := copy1EvenEquiv 0
          let ρ_SM1 := permMatrix5 even32DemonCopyPerm *ᵥ prodDist pS0 (Pi.single e0 (1 : ℝ))
          0 < β → W_ext ≤ (1 / β) * (4 * Real.log 2) → IsProbDist ρ_MB1 →
          shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
          marginalL ρ_MB1 = Pi.single e0 (1 : ℝ) →
          let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
          mutualInfo ρ_SM1 = Real.log 16 ∧
          Real.log 16 = 4 * Real.log 2 ∧
          (1 / β) * (4 * Real.log 2) ≤ Q_erase ∧
          W_ext - Q_erase ≤ 0)) ∧
      (Function.Injective fccDemonSort ∧
        (∀ x : FCC12, (((fccDemonSort (x, false)).1.1 0).val % 2 == 0) = true) ∧
        (∀ {B : Type} [Fintype B] [Nonempty B] (E_B : B → ℝ) (β : ℝ)
          (Ω₂ : (FCC12 × Bool) × B → ℝ) (ρ_MB1 : Bool × B → ℝ),
          let pS0 : FCC12 → ℝ := fun _ => (1 / 864 : ℝ)
          let ρ_SM1 := permMatrix5 fccDemonSortPerm *ᵥ prodDist pS0 (Pi.single false (1 : ℝ))
          0 < β → IsProbDist Ω₂ →
          shannonEntropy (prodDist ρ_SM1 (gibbsDist E_B β)) ≤ shannonEntropy Ω₂ →
          marginalL Ω₂ = prodDist pS0 (marginalR ρ_SM1) →
          IsProbDist ρ_MB1 →
          shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
          marginalL ρ_MB1 = Pi.single false (1 : ℝ) →
          let Q_in2 := -(meanEnergy (marginalR Ω₂) E_B - meanEnergy (gibbsDist E_B β) E_B)
          let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
          shannonEntropy pS0 = Real.log 864 ∧
          shannonEntropy (marginalL ρ_SM1) = Real.log 432 ∧
          shannonEntropy (marginalR ρ_SM1) = Real.log 2 ∧
          Q_in2 ≤ (1 / β) * Real.log 2 ∧
          (1 / β) * Real.log 2 ≤ Q_erase ∧
          Q_in2 - Q_erase ≤ 0) ∧
        (∀ {B : Type} [Fintype B] [Nonempty B] (E_B : B → ℝ) (β : ℝ) (W_ext : ℝ)
          (ρ_MB1 : FCC12 × B → ℝ),
          let pS0 : FCC12 → ℝ := fun _ => (1 / 864 : ℝ)
          let ρ_SM1 := permMatrix5 fccDemonCopyPerm *ᵥ prodDist pS0 (Pi.single (0 : FCC12) (1 : ℝ))
          0 < β → W_ext ≤ (1 / β) * Real.log 864 → IsProbDist ρ_MB1 →
          shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
          marginalL ρ_MB1 = Pi.single (0 : FCC12) (1 : ℝ) →
          let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
          mutualInfo ρ_SM1 = Real.log 864 ∧
          (1 / β) * Real.log 864 ≤ Q_erase ∧
          W_ext - Q_erase ≤ 0))) := by
  have hB5 := CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics
  have hP4 := CleanCrystal_Landauer_MaxwellDemon_And_PoincareRecurrence_OnCrystal
  have heven_card : Fintype.card Even32 = 16 :=
    CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor.2.2.1.1
  have hfcc_card : Fintype.card FCC12 = 864 :=
    CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ⟨hP4.2.1.2.1.1, hP4.2.1.2.1.2.1, ?_, ?_⟩,
      ⟨hP4.2.1.2.2.2.1, hP4.2.1.2.2.2.2.1, ?_, ?_⟩⟩⟩
  · intro S M _ _ ρ hρ
    obtain ⟨hkl, hnn, hiff, hce, hce_nn, _, hle_R, _⟩ := mutualInfo_laws ρ hρ
    exact ⟨hkl, hnn, hiff, hce, hce_nn, hle_R⟩
  · intro S _ _ p E β hp hβ
    exact (hB5.1.2.1 p E β hp).2 hβ
  · intro S M B _ _ _ _ _ _ pS0 m0 E_B β σ hpS0 hβ
    have hdc := demon_cycle_general pS0 hpS0 m0 E_B β hβ σ
    exact ⟨hdc.2.1, hdc.2.2.2.2.2.1, hdc.2.2.2.2.2.2.2.2.1, hdc.2.2.2.2.2.2.2.2.2.2.1,
      hdc.2.2.2.2.2.2.2.2.2.2.2.1, hdc.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hdc.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro n B _ _ _ E_B β W_ext ρ_MB1 pS0 ρ_SM1 hβ hW hMB1 hHMB hmL Q_erase
    have : Nonempty (Fin n) := ⟨0⟩
    obtain ⟨hpS0, hHS0⟩ := shannonEntropy_uniform_of_card (Fintype.card_fin n)
    have hst := szilard_copy_stats pS0 hpS0 (0 : Fin n)
      (Equiv.refl (Fin n)) (finDemonCopyPerm n) (fun _ => rfl)
      (fun s => Prod.ext rfl (add_zero s))
    have hdc := demon_cycle_general pS0 hpS0 (0 : Fin n) E_B β hβ (finDemonCopyPerm n)
    have hW' : W_ext ≤ (1 / β) * mutualInfo ρ_SM1 := by
      rw [hst.2.2.2.2.1, hHS0]; exact hW
    have hd3 := hdc.2.2.2.2.2.2.2.2.2.2.2.2.2 W_ext ρ_MB1 hW' hMB1 hHMB hmL
    refine ⟨by rw [hst.2.2.2.2.1, hHS0], by rw [hst.2.2.1, hHS0], ?_, hd3.2.2.1⟩
    rw [hst.2.2.1, hHS0] at hd3
    exact hd3.2.1
  · intro B _ _ E_B β W_ext ρ_MB1 pS0 ρ_SM1 hβ hW hMB1 hHMB hmL Q_erase
    obtain ⟨hpS0, hHS0⟩ := shannonEntropy_uniform_of_card Fintype.card_bool
    norm_num at hpS0 hHS0
    have hst := szilard_copy_stats pS0 hpS0 false
      (Equiv.refl Bool) boolDemonCopyPerm (fun _ => rfl)
      (fun s => by cases s <;> rfl)
    have hdc := demon_cycle_general pS0 hpS0 false E_B β hβ boolDemonCopyPerm
    have hW' : W_ext ≤ (1 / β) * mutualInfo ρ_SM1 := by
      rw [hst.2.2.2.2.1, hHS0]; exact hW
    have hd3 := hdc.2.2.2.2.2.2.2.2.2.2.2.2.2 W_ext ρ_MB1 hW' hMB1 hHMB hmL
    refine ⟨by rw [hst.2.2.2.2.1, hHS0], ?_, hd3.2.2.1⟩
    rw [hst.2.2.1, hHS0] at hd3
    exact hd3.2.1
  · intro B _ _ E_B β Ω₂ ρ_MB1 pS0 ρ_SM1 hβ hΩ2 hHΩ hmL2 hMB1 hHMB hmL Q_in2 Q_erase
    have hst := cl10_sort_cycle_stats
    have hdc := demon_cycle_general pS0 hst.1 false E_B β hβ cl10DemonSortPerm
    have hd2 := hdc.2.2.2.2.2.2.2.2.2.2.2.2.1 Ω₂ hΩ2 hHΩ hmL2
    have hd3 := hd2.2 ρ_MB1 hMB1 hHMB hmL
    rw [hst.2.2.2.2.2.2.1] at hd2 hd3
    exact ⟨hst.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hd2.1, hd3.1, hd3.2.1⟩
  · intro B _ _ E_B β W_ext ρ_MB1 pS0 e0 ρ_SM1 hβ hW hMB1 hHMB hmL Q_erase
    have : Nonempty Even32 := ⟨copy1EvenEquiv 0⟩
    obtain ⟨hpS0, hHS0⟩ := shannonEntropy_uniform_of_card heven_card
    norm_num at hpS0 hHS0
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hst := szilard_copy_stats pS0 hpS0 e0
      (Equiv.refl Even32) even32DemonCopyPerm (fun _ => rfl)
      (fun e => by dsimp only [e0]; simp [even32DemonCopyPerm])
    have hdc := demon_cycle_general pS0 hpS0 e0 E_B β hβ even32DemonCopyPerm
    have hW' : W_ext ≤ (1 / β) * mutualInfo ρ_SM1 := by
      rw [hst.2.2.2.2.1, hHS0, hlog16]; exact hW
    have hd3 := hdc.2.2.2.2.2.2.2.2.2.2.2.2.2 W_ext ρ_MB1 hW' hMB1 hHMB hmL
    refine ⟨by rw [hst.2.2.2.2.1, hHS0], hlog16, ?_, hd3.2.2.1⟩
    rw [hst.2.2.1, hHS0, hlog16] at hd3
    exact hd3.2.1
  · intro B _ _ E_B β Ω₂ ρ_MB1 pS0 ρ_SM1 hβ hΩ2 hHΩ hmL2 hMB1 hHMB hmL Q_in2 Q_erase
    have hst := fcc_sort_cycle_stats
    have hdc := demon_cycle_general pS0 hst.1 false E_B β hβ fccDemonSortPerm
    have hd2 := hdc.2.2.2.2.2.2.2.2.2.2.2.2.1 Ω₂ hΩ2 hHΩ hmL2
    have hd3 := hd2.2 ρ_MB1 hMB1 hHMB hmL
    rw [hst.2.2.2.2.2.1] at hd2 hd3
    exact ⟨hst.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hd2.1, hd3.1, hd3.2.1⟩
  · intro B _ _ E_B β W_ext ρ_MB1 pS0 ρ_SM1 hβ hW hMB1 hHMB hmL Q_erase
    have : Nonempty FCC12 := ⟨0⟩
    obtain ⟨hpS0, hHS0⟩ := shannonEntropy_uniform_of_card hfcc_card
    norm_num at hpS0 hHS0
    have hst := szilard_copy_stats pS0 hpS0 (0 : FCC12)
      (Equiv.refl FCC12) fccDemonCopyPerm (fun _ => rfl)
      (fun x => Prod.ext rfl (add_zero x))
    have hdc := demon_cycle_general pS0 hpS0 (0 : FCC12) E_B β hβ fccDemonCopyPerm
    have hW' : W_ext ≤ (1 / β) * mutualInfo ρ_SM1 := by
      rw [hst.2.2.2.2.1, hHS0]; exact hW
    have hd3 := hdc.2.2.2.2.2.2.2.2.2.2.2.2.2 W_ext ρ_MB1 hW' hMB1 hHMB hmL
    refine ⟨by rw [hst.2.2.2.2.1, hHS0], ?_, hd3.2.2.1⟩
    rw [hst.2.2.1, hHS0] at hd3
    exact hd3.2.1


/-! ## §2 Tolman's Law: Radiative Detailed Balance, Clausius/Carnot, Gibbs Invariance, `E_1` Shares, and `FCC12` (`CRY-111`) -/

/-- Stefan-Boltzmann blackbody radiation energy density `u_rad(T) = (π^2 / 15) T^4`. -/
noncomputable def uRad (T : ℝ) : ℝ :=
  (Real.pi ^ 2 / 15) * T ^ 4

/-- Static Schwarzschild Tolman local equilibrium temperature `T_loc(r) = T_inf / lapseSchw r_s r`. -/
noncomputable def T_Schw_Tolman (T_inf r_s r : ℝ) : ℝ :=
  T_inf / lapseSchw r_s r

/-- Parameterized `FCC12` weak-field clock lapse `N_FCC_eps ε x = N_FCC (ε / 2) 1 x = √(1 - ε green0FCC x)`. -/
noncomputable def N_FCC_eps (ε : ℝ) (x : FCC12) : ℝ :=
  N_FCC (ε / 2) 1 x

/-- Clean-crystal `FCC12` discrete Tolman local temperature `T_FCC T_inf ε x = T_inf / N_FCC_eps ε x`. -/
noncomputable def T_FCC (T_inf ε : ℝ) (x : FCC12) : ℝ :=
  T_inf / N_FCC_eps ε x

/-- Localized `FCC12` core-plus-shell Tolman temperature `T_core_FCC T_inf G M x = T_inf / N_core_FCC G M x`. -/
noncomputable def T_core_FCC (T_inf G M : ℝ) (x : FCC12) : ℝ :=
  T_inf / N_core_FCC G M x

private lemma gibbsDist_isProbDist_local {S : Type*} [Fintype S] [Nonempty S]
    (E : S → ℝ) (β : ℝ) :
    IsProbDist (gibbsDist E β) ∧ (∀ s : S, 0 < gibbsDist E β s) := by
  have hZ : 0 < Z_part E β := by
    unfold Z_part
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hpos : ∀ s : S, 0 < gibbsDist E β s := fun s => div_pos (Real.exp_pos _) hZ
  have hsum : ∑ s : S, gibbsDist E β s = 1 := by
    unfold gibbsDist
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  exact ⟨⟨fun s => (hpos s).le, hsum⟩, hpos⟩

private lemma tolman_nBose_iff (T1 T2 N1 N2 ω1 : ℝ)
    (hT1 : 0 < T1) (hT2 : 0 < T2) (hN1 : 0 < N1) (hN2 : 0 < N2) (hω1 : 0 < ω1) :
    let ω2 := (N1 / N2) * ω1
    nBose (1 / T1) ω1 = nBose (1 / T2) ω2 ↔ T1 * N1 = T2 * N2 := by
  intro ω2
  have hPL := PlancksLaw_BoseEinstein_TwoTTPolarizations_WienUVCutoff_And_StefanBoltzmannT4.1
  have hω2 : 0 < ω2 := mul_pos (div_pos hN1 hN2) hω1
  have hβ1 : 0 < 1 / T1 := one_div_pos.mpr hT1
  have hβ2 : 0 < 1 / T2 := one_div_pos.mpr hT2
  have hn1 : nBose (1 / T1) ω1 = 1 / (Real.exp ((1 / T1) * ω1) - 1) := (hPL (1 / T1) ω1 hβ1 hω1).2.2.2.1
  have hn2 : nBose (1 / T2) ω2 = 1 / (Real.exp ((1 / T2) * ω2) - 1) := (hPL (1 / T2) ω2 hβ2 hω2).2.2.2.1
  have hd1 : 0 < Real.exp ((1 / T1) * ω1) - 1 := by
    have := Real.one_lt_exp_iff.mpr (mul_pos hβ1 hω1); linarith
  have hd2 : 0 < Real.exp ((1 / T2) * ω2) - 1 := by
    have := Real.one_lt_exp_iff.mpr (mul_pos hβ2 hω2); linarith
  rw [hn1, hn2]
  constructor
  · intro heq
    have hrec : Real.exp ((1 / T1) * ω1) - 1 = Real.exp ((1 / T2) * ω2) - 1 := by
      have hinv := congrArg Inv.inv heq
      simpa only [one_div, inv_inv] using hinv
    have hexp : Real.exp ((1 / T1) * ω1) = Real.exp ((1 / T2) * ω2) := by linarith
    have harg : (1 / T1) * ω1 = (1 / T2) * ω2 := by
      have hlog := congrArg Real.log hexp
      rwa [Real.log_exp, Real.log_exp] at hlog
    dsimp only [ω2] at harg
    have hdiv : (1 / T1) = (1 / T2) * (N1 / N2) := by
      calc (1 / T1) = ((1 / T1) * ω1) / ω1 := by field_simp [hω1.ne']
        _ = ((1 / T2) * ((N1 / N2) * ω1)) / ω1 := by rw [harg]
        _ = (1 / T2) * (N1 / N2) := by field_simp [hω1.ne']
    have hmul : T2 * N2 = T1 * N1 := by
      calc T2 * N2 = (1 / T1) * (T1 * T2 * N2) := by field_simp [hT1.ne']
        _ = ((1 / T2) * (N1 / N2)) * (T1 * T2 * N2) := by rw [hdiv]
        _ = T1 * N1 := by field_simp [hT2.ne', hN2.ne']
    exact hmul.symm
  · intro htol
    have harg : (1 / T1) * ω1 = (1 / T2) * ω2 := by
      dsimp only [ω2]
      calc (1 / T1) * ω1 = (ω1 * (T2 * N2)) / (T1 * T2 * N2) := by
            field_simp [hT1.ne', hT2.ne', hN2.ne']
        _ = (ω1 * (T1 * N1)) / (T1 * T2 * N2) := by rw [htol]
        _ = (1 / T2) * ((N1 / N2) * ω1) := by field_simp [hT1.ne', hT2.ne', hN2.ne']
    rw [harg]

private lemma tolman_stefan_boltzmann_iff (T1 T2 N1 N2 : ℝ)
    (hT1 : 0 < T1) (hT2 : 0 < T2) (hN1 : 0 < N1) (hN2 : 0 < N2) :
    uRad T1 * N1 ^ 4 = uRad T2 * N2 ^ 4 ↔ T1 * N1 = T2 * N2 := by
  have hpi : 0 < Real.pi ^ 2 / 15 := by positivity
  have hpos1 : 0 < T1 * N1 := mul_pos hT1 hN1
  have hpos2 : 0 < T2 * N2 := mul_pos hT2 hN2
  unfold uRad
  constructor
  · intro heq
    have hpow : (T1 * N1) ^ 4 = (T2 * N2) ^ 4 := by
      have h1 : (Real.pi ^ 2 / 15) * (T1 * N1) ^ 4 = (Real.pi ^ 2 / 15) * (T2 * N2) ^ 4 := by
        calc (Real.pi ^ 2 / 15) * (T1 * N1) ^ 4 = (Real.pi ^ 2 / 15) * T1 ^ 4 * N1 ^ 4 := by ring
          _ = (Real.pi ^ 2 / 15) * T2 ^ 4 * N2 ^ 4 := heq
          _ = (Real.pi ^ 2 / 15) * (T2 * N2) ^ 4 := by ring
      exact mul_left_cancel₀ hpi.ne' h1
    have hfac : (T1 * N1 - T2 * N2) * ((T1 * N1 + T2 * N2) * ((T1 * N1) ^ 2 + (T2 * N2) ^ 2)) = 0 := by
      linear_combination hpow
    have hpos_fac : 0 < (T1 * N1 + T2 * N2) * ((T1 * N1) ^ 2 + (T2 * N2) ^ 2) := by positivity
    have hzero := (mul_eq_zero.mp hfac).resolve_right hpos_fac.ne'
    linarith
  · intro htol
    calc (Real.pi ^ 2 / 15) * T1 ^ 4 * N1 ^ 4
        = (Real.pi ^ 2 / 15) * (T1 * N1) ^ 4 := by ring
      _ = (Real.pi ^ 2 / 15) * (T2 * N2) ^ 4 := by rw [htol]
      _ = (Real.pi ^ 2 / 15) * T2 ^ 4 * N2 ^ 4 := by ring

private lemma tolman_gibbs_iff {S : Type} [Fintype S] [Nonempty S]
    (E1 : S → ℝ) (T1 T2 N1 N2 : ℝ)
    (hT1 : 0 < T1) (hT2 : 0 < T2) (hN1 : 0 < N1) (hN2 : 0 < N2) :
    let E2 : S → ℝ := fun s => (N1 / N2) * E1 s
    (T1 * N1 = T2 * N2 →
      Z_part E1 (1 / T1) = Z_part E2 (1 / T2) ∧
      gibbsDist E1 (1 / T1) = gibbsDist E2 (1 / T2) ∧
      shannonEntropy (gibbsDist E1 (1 / T1)) = shannonEntropy (gibbsDist E2 (1 / T2)) ∧
      klDiv (gibbsDist E1 (1 / T1)) (gibbsDist E2 (1 / T2)) = 0) ∧
    ((∃ s1 s2 : S, E1 s1 ≠ E1 s2) →
      (gibbsDist E1 (1 / T1) = gibbsDist E2 (1 / T2) ↔ T1 * N1 = T2 * N2) ∧
      (klDiv (gibbsDist E1 (1 / T1)) (gibbsDist E2 (1 / T2)) = 0 ↔ T1 * N1 = T2 * N2)) := by
  intro E2
  have hB5 := CleanCrystal_BoltzmannDistribution_MaxEntropy_And_LawsOfThermodynamics
  have hbw : T1 * N1 = T2 * N2 →
      Z_part E1 (1 / T1) = Z_part E2 (1 / T2) ∧
      gibbsDist E1 (1 / T1) = gibbsDist E2 (1 / T2) ∧
      shannonEntropy (gibbsDist E1 (1 / T1)) = shannonEntropy (gibbsDist E2 (1 / T2)) ∧
      klDiv (gibbsDist E1 (1 / T1)) (gibbsDist E2 (1 / T2)) = 0 := by
    intro htol
    have hexp_arg : ∀ s : S, -(1 / T1) * E1 s = -(1 / T2) * E2 s := fun s => by
      dsimp only [E2]
      calc -(1 / T1) * E1 s
          = -(E1 s * (T2 * N2)) / (T1 * T2 * N2) := by field_simp [hT1.ne', hT2.ne', hN2.ne']
        _ = -(E1 s * (T1 * N1)) / (T1 * T2 * N2) := by rw [htol]
        _ = -(1 / T2) * ((N1 / N2) * E1 s) := by field_simp [hT1.ne', hT2.ne', hN2.ne']
    have hZ : Z_part E1 (1 / T1) = Z_part E2 (1 / T2) := by
      unfold Z_part
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hexp_arg s]
    have hg : gibbsDist E1 (1 / T1) = gibbsDist E2 (1 / T2) := by
      ext s
      unfold gibbsDist
      rw [hexp_arg s, hZ]
    have hH : shannonEntropy (gibbsDist E1 (1 / T1)) = shannonEntropy (gibbsDist E2 (1 / T2)) := by
      rw [hg]
    have hkl : klDiv (gibbsDist E1 (1 / T1)) (gibbsDist E2 (1 / T2)) = 0 := by
      rw [hg]
      obtain ⟨hp, hpos⟩ := gibbsDist_isProbDist_local E2 (1 / T2)
      exact (hB5.1.1 (gibbsDist E2 (1 / T2)) (gibbsDist E2 (1 / T2)) hp hp hpos).2.mpr rfl
    exact ⟨hZ, hg, hH, hkl⟩
  refine ⟨hbw, fun ⟨s1, s2, hs12⟩ => ?_⟩
  have hiff_gibbs : gibbsDist E1 (1 / T1) = gibbsDist E2 (1 / T2) ↔ T1 * N1 = T2 * N2 := by
    constructor
    · intro hgeq
      have hZ1 : 0 < Z_part E1 (1 / T1) := by
        unfold Z_part; exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have hZ2 : 0 < Z_part E2 (1 / T2) := by
        unfold Z_part; exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have hg1 : gibbsDist E1 (1 / T1) s1 = gibbsDist E2 (1 / T2) s1 := congrFun hgeq s1
      have hg2 : gibbsDist E1 (1 / T1) s2 = gibbsDist E2 (1 / T2) s2 := congrFun hgeq s2
      have hrat : gibbsDist E1 (1 / T1) s1 / gibbsDist E1 (1 / T1) s2 =
          gibbsDist E2 (1 / T2) s1 / gibbsDist E2 (1 / T2) s2 := by
        rw [hg1, hg2]
      have hrat1 : gibbsDist E1 (1 / T1) s1 / gibbsDist E1 (1 / T1) s2 =
          Real.exp (-(1 / T1) * (E1 s1 - E1 s2)) := by
        unfold gibbsDist
        rw [div_div_div_cancel_right₀ hZ1.ne', ← Real.exp_sub]
        congr 1; ring
      have hrat2 : gibbsDist E2 (1 / T2) s1 / gibbsDist E2 (1 / T2) s2 =
          Real.exp (-(1 / T2) * (N1 / N2) * (E1 s1 - E1 s2)) := by
        unfold gibbsDist
        dsimp only [E2]
        rw [div_div_div_cancel_right₀ hZ2.ne', ← Real.exp_sub]
        congr 1; ring
      rw [hrat1, hrat2] at hrat
      have hlog := congrArg Real.log hrat
      rw [Real.log_exp, Real.log_exp] at hlog
      have hdE : E1 s1 - E1 s2 ≠ 0 := sub_ne_zero.mpr hs12
      have hcoeff : -(1 / T1) = -(1 / T2) * (N1 / N2) := by
        calc -(1 / T1) = (-(1 / T1) * (E1 s1 - E1 s2)) / (E1 s1 - E1 s2) := by field_simp [hdE]
          _ = (-(1 / T2) * (N1 / N2) * (E1 s1 - E1 s2)) / (E1 s1 - E1 s2) := by rw [hlog]
          _ = -(1 / T2) * (N1 / N2) := by field_simp [hdE]
      have hmul : T2 * N2 = T1 * N1 := by
        calc T2 * N2 = -(1 / T1) * -(T1 * T2 * N2) := by field_simp [hT1.ne']
          _ = (-(1 / T2) * (N1 / N2)) * -(T1 * T2 * N2) := by rw [hcoeff]
          _ = T1 * N1 := by field_simp [hT2.ne', hN2.ne']
      exact hmul.symm
    · intro htol; exact (hbw htol).2.1
  obtain ⟨hp1, _⟩ := gibbsDist_isProbDist_local E1 (1 / T1)
  obtain ⟨hp2, hpos2⟩ := gibbsDist_isProbDist_local E2 (1 / T2)
  have hkl_iff : klDiv (gibbsDist E1 (1 / T1)) (gibbsDist E2 (1 / T2)) = 0 ↔
      gibbsDist E1 (1 / T1) = gibbsDist E2 (1 / T2) :=
    (hB5.1.1 (gibbsDist E1 (1 / T1)) (gibbsDist E2 (1 / T2)) hp1 hp2 hpos2).2
  exact ⟨hiff_gibbs, hkl_iff.trans hiff_gibbs⟩

private lemma pow_four_lt_of_pos_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a ^ 4 < b ^ 4 := by
  have h2 : a ^ 2 < b ^ 2 := by nlinarith
  nlinarith [sq_nonneg a, sq_nonneg b]

private lemma tolman_clausius_laws :
    (∀ T1 T2 N1 N2 δQ1 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 →
      let δQ2 := (N1 / N2) * δQ1
      δQ2 / T2 - δQ1 / T1 = (δQ1 / (T1 * T2 * N2)) * (T1 * N1 - T2 * N2) ∧
      (δQ1 ≠ 0 → (δQ2 / T2 - δQ1 / T1 = 0 ↔ T1 * N1 = T2 * N2)) ∧
      (0 < δQ1 → (0 ≤ δQ2 / T2 - δQ1 / T1 ↔ T2 * N2 ≤ T1 * N1) ∧
        (0 < δQ2 / T2 - δQ1 / T1 ↔ T2 * N2 < T1 * N1))) ∧
    (∀ T1 T2 N1 N2 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 →
      (∀ ΔQ1 ΔQ2 : ℝ, N1 * ΔQ1 + N2 * ΔQ2 = 0 →
        (T1 * N1 = T2 * N2 → ΔQ1 / T1 + ΔQ2 / T2 = 0) ∧
        (0 < ΔQ2 → (0 ≤ ΔQ1 / T1 + ΔQ2 / T2 ↔ T2 * N2 ≤ T1 * N1))) ∧
      ((∀ ΔQ1 ΔQ2 : ℝ, N1 * ΔQ1 + N2 * ΔQ2 = 0 → 0 ≤ ΔQ1 / T1 + ΔQ2 / T2) ↔ T1 * N1 = T2 * N2)) := by
  refine ⟨?_, ?_⟩
  · intro T1 T2 N1 N2 δQ1 hT1 hT2 hN1 hN2 δQ2
    have halg : δQ2 / T2 - δQ1 / T1 = (δQ1 / (T1 * T2 * N2)) * (T1 * N1 - T2 * N2) := by
      dsimp only [δQ2]; field_simp [hT1.ne', hT2.ne', hN2.ne']
    have hden_pos : 0 < T1 * T2 * N2 := by positivity
    refine ⟨halg, fun hQ => ?_, fun hQ => ?_⟩
    · rw [halg, mul_eq_zero, div_eq_zero_iff]
      simp only [hQ, hden_pos.ne', or_self, false_or, sub_eq_zero]
    · have hfac : 0 < δQ1 / (T1 * T2 * N2) := div_pos hQ hden_pos
      rw [halg]
      exact ⟨by constructor <;> intro h <;> nlinarith,
        by constructor <;> intro h <;> nlinarith⟩
  · intro T1 T2 N1 N2 hT1 hT2 hN1 hN2
    have hcons : ∀ ΔQ1 ΔQ2 : ℝ, N1 * ΔQ1 + N2 * ΔQ2 = 0 →
        ΔQ1 / T1 + ΔQ2 / T2 = (ΔQ2 / (T1 * T2 * N1)) * (T1 * N1 - T2 * N2) := by
      intro ΔQ1 ΔQ2 hbal
      have hQ1 : ΔQ1 = -(N2 * ΔQ2) / N1 := by
        have h1 : N1 * ΔQ1 = -(N2 * ΔQ2) := by linarith
        calc ΔQ1 = (N1 * ΔQ1) / N1 := by field_simp [hN1.ne']
          _ = -(N2 * ΔQ2) / N1 := by rw [h1]
      rw [hQ1]
      field_simp [hT1.ne', hT2.ne', hN1.ne']
      ring
    refine ⟨fun ΔQ1 ΔQ2 hbal => ⟨fun htol => ?_, fun hQ2 => ?_⟩, ?_⟩
    · rw [hcons ΔQ1 ΔQ2 hbal, htol, sub_self, mul_zero]
    · have hfac : 0 < ΔQ2 / (T1 * T2 * N1) := div_pos hQ2 (by positivity)
      rw [hcons ΔQ1 ΔQ2 hbal]
      constructor <;> intro h <;> nlinarith
    · constructor
      · intro hforall
        have hpos_ex := hforall (-N2) N1 (by ring)
        have hneg_ex := hforall N2 (-N1) (by ring)
        rw [hcons (-N2) N1 (by ring)] at hpos_ex
        rw [hcons N2 (-N1) (by ring)] at hneg_ex
        have hf1 : 0 < N1 / (T1 * T2 * N1) := div_pos hN1 (by positivity)
        have hneg_eq : (-N1) / (T1 * T2 * N1) * (T1 * N1 - T2 * N2) =
            -(N1 / (T1 * T2 * N1) * (T1 * N1 - T2 * N2)) := by ring
        rw [hneg_eq] at hneg_ex
        nlinarith
      · intro htol ΔQ1 ΔQ2 hbal
        rw [hcons ΔQ1 ΔQ2 hbal, htol, sub_self, mul_zero]

/-- **Section Theorem 2 (`TolmansLaw_RadiativeDetailedBalance_Clausius_E1Shares_And_FCC12`, `CRY-111`):**
All four independent clean-crystal derivations of Tolman's law `T_1 * N_1 = T_2 * N_2`
(`T_loc(r) * lapseSchw r_s r = T_inf`):
1. **Planck Radiative Detailed Balance + Stefan-Boltzmann + `E_1` Shares (`PlancksLaw` + `NewtonAndRedshift`):**
   `nBose (1/T_1) ω_1 = nBose (1/T_2) ((N_1/N_2) ω_1)` iff `T_1 N_1 = T_2 N_2`; `uPlanck / ω^3`
   invariance iff `T_1 N_1 = T_2 N_2`; `u_rad(T_1) N_1^4 = u_rad(T_2) N_2^4` iff `T_1 N_1 = T_2 N_2`;
   `T_1^2 (e1AlphaShare N_1 / e1OmegaShare N_1) = T_2^2 (e1AlphaShare N_2 / e1OmegaShare N_2)` iff
   `T_1 N_1 = T_2 N_2`; and Schwarzschild deep-well heating `T_loc(r_2) < T_loc(r_1)` (`r_1 < r_2`).
2. **Clausius / Carnot Gravitational Heat Engine:**
   Redshifted heat transport `δQ_2 = (N_1/N_2) δQ_1` has `δQ_2 / T_2 - δQ_1 / T_1 = 0` iff
   `T_1 N_1 = T_2 N_2`, and heat flows strictly from higher `T * N` to lower `T * N` (`ΔS_tot > 0`).
3. **Gibbs-Boltzmann Invariance (`Part5.gibbsDist` & `klDiv`):**
   `gibbsDist E_1 (1/T_1) = gibbsDist ((N_1/N_2) E_1) (1/T_2)` (and `klDiv = 0`) holds iff
   `T_1 N_1 = T_2 N_2` for any non-degenerate spectrum (instantiated on `E_{12}` `![0, ω_1]`).
4. **Clean-Crystal `FCC12` (`864`-Site) Discrete Tolman Profile:**
   `T_FCC T_inf ε x * N_FCC_eps ε x = T_inf` for all `x : FCC12` (`0 < ε < 1 / green0FCC 0`), with
   strict gravitational heating at the mass core `T_FCC T_inf ε x < T_FCC T_inf ε 0` and
   `E_FCC12_thermal (1 / T_FCC T_inf ε x) < E_FCC12_thermal (1 / T_FCC T_inf ε 0)` across all
   `863` off-core sites `x ≠ 0` (plus localized `N_core_FCC` neighbor gradient). -/
theorem TolmansLaw_RadiativeDetailedBalance_Clausius_E1Shares_And_FCC12 :
    ((∀ T1 T2 N1 N2 ω1 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 → 0 < ω1 →
        let ω2 := (N1 / N2) * ω1
        (nBose (1 / T1) ω1 = nBose (1 / T2) ω2 ↔ T1 * N1 = T2 * N2) ∧
        (uPlanck (1 / T1) ω1 / ω1 ^ 3 = uPlanck (1 / T2) ω2 / ω2 ^ 3 ↔ T1 * N1 = T2 * N2)) ∧
      (∀ T1 T2 N1 N2 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 →
        ((∀ ω1 : ℝ, 0 < ω1 → nBose (1 / T1) ω1 = nBose (1 / T2) ((N1 / N2) * ω1)) ↔ T1 * N1 = T2 * N2) ∧
        (∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T1) ω) = uRad T1 ∧
        ((∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T1) ω) * N1 ^ 4 =
            (∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T2) ω) * N2 ^ 4 ↔ T1 * N1 = T2 * N2) ∧
        (uRad T1 * N1 ^ 4 = uRad T2 * N2 ^ 4 ↔ T1 * N1 = T2 * N2) ∧
        (T1 ^ 2 * (e1AlphaShare N1 / e1OmegaShare N1) =
            T2 ^ 2 * (e1AlphaShare N2 / e1OmegaShare N2) ↔ T1 * N1 = T2 * N2)) ∧
      (∀ T_inf r_s r1 r2 : ℝ, 0 < T_inf → 0 < r_s → r_s < r1 → r1 < r2 →
        let N1 := lapseSchw r_s r1
        let N2 := lapseSchw r_s r2
        let T1 := T_Schw_Tolman T_inf r_s r1
        let T2 := T_Schw_Tolman T_inf r_s r2
        T1 * N1 = T_inf ∧ T2 * N2 = T_inf ∧ T1 * N1 = T2 * N2 ∧
        0 < T2 ∧ T2 < T1 ∧
        uRad T1 = (Real.pi ^ 2 / 15) * (T_inf / N1) ^ 4 ∧
        uRad T1 * N1 ^ 4 = uRad T_inf ∧ uRad T2 < uRad T1 ∧
        ∀ ω1 : ℝ, 0 < ω1 → nBose (1 / T1) ω1 = nBose (1 / T2) (ω1 * zRatio r_s r1 r2))) ∧
    ((∀ T1 T2 N1 N2 δQ1 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 →
        let δQ2 := (N1 / N2) * δQ1
        δQ2 / T2 - δQ1 / T1 = (δQ1 / (T1 * T2 * N2)) * (T1 * N1 - T2 * N2) ∧
        (δQ1 ≠ 0 → (δQ2 / T2 - δQ1 / T1 = 0 ↔ T1 * N1 = T2 * N2)) ∧
        (0 < δQ1 → (0 ≤ δQ2 / T2 - δQ1 / T1 ↔ T2 * N2 ≤ T1 * N1) ∧
          (0 < δQ2 / T2 - δQ1 / T1 ↔ T2 * N2 < T1 * N1))) ∧
      (∀ T1 T2 N1 N2 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 →
        (∀ ΔQ1 ΔQ2 : ℝ, N1 * ΔQ1 + N2 * ΔQ2 = 0 →
          (T1 * N1 = T2 * N2 → ΔQ1 / T1 + ΔQ2 / T2 = 0) ∧
          (0 < ΔQ2 → (0 ≤ ΔQ1 / T1 + ΔQ2 / T2 ↔ T2 * N2 ≤ T1 * N1))) ∧
        ((∀ ΔQ1 ΔQ2 : ℝ, N1 * ΔQ1 + N2 * ΔQ2 = 0 → 0 ≤ ΔQ1 / T1 + ΔQ2 / T2) ↔ T1 * N1 = T2 * N2)) ∧
      (∀ T1 T2 r_s r1 r2 : ℝ, 0 < T1 → 0 < T2 → 0 < r_s → r_s < r1 → r_s < r2 →
        ((1 - T2 / T1 = 1 - zRatio r_s r1 r2) ↔ T1 * lapseSchw r_s r1 = T2 * lapseSchw r_s r2))) ∧
    ((∀ {S : Type} [Fintype S] [Nonempty S] (E1 : S → ℝ) (T1 T2 N1 N2 : ℝ),
        0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 →
        let E2 : S → ℝ := fun s => (N1 / N2) * E1 s
        (T1 * N1 = T2 * N2 →
          Z_part E1 (1 / T1) = Z_part E2 (1 / T2) ∧
          gibbsDist E1 (1 / T1) = gibbsDist E2 (1 / T2) ∧
          shannonEntropy (gibbsDist E1 (1 / T1)) = shannonEntropy (gibbsDist E2 (1 / T2)) ∧
          klDiv (gibbsDist E1 (1 / T1)) (gibbsDist E2 (1 / T2)) = 0) ∧
        ((∃ s1 s2 : S, E1 s1 ≠ E1 s2) →
          (gibbsDist E1 (1 / T1) = gibbsDist E2 (1 / T2) ↔ T1 * N1 = T2 * N2) ∧
          (klDiv (gibbsDist E1 (1 / T1)) (gibbsDist E2 (1 / T2)) = 0 ↔ T1 * N1 = T2 * N2))) ∧
      (∀ T1 T2 N1 N2 ω1 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 → 0 < ω1 →
        (gibbsDist (![0, ω1] : Fin 2 → ℝ) (1 / T1) =
            gibbsDist (![0, (N1 / N2) * ω1] : Fin 2 → ℝ) (1 / T2) ↔ T1 * N1 = T2 * N2))) ∧
    ((0 < green0FCC 0 ∧ (Finset.univ.erase (0 : FCC12)).card = 863) ∧
      (∀ G M : ℝ, ∀ x : FCC12, N_FCC_eps (2 * G * M) x = N_FCC G M x) ∧
      (∀ T_inf ε : ℝ, 0 < T_inf → 0 < ε → ε < 1 / green0FCC 0 →
        (∀ x : FCC12, 0 < N_FCC_eps ε x ∧ 0 < T_FCC T_inf ε x ∧ T_FCC T_inf ε x * N_FCC_eps ε x = T_inf) ∧
        (∀ x : FCC12, x ≠ 0 →
          T_FCC T_inf ε x < T_FCC T_inf ε 0 ∧
          E_FCC12_thermal (1 / T_FCC T_inf ε x) < E_FCC12_thermal (1 / T_FCC T_inf ε 0))) ∧
      (∀ T_inf G M : ℝ, 0 < T_inf → 0 < G → 0 < M → 2 * G * M < 1 →
        (∀ e : Fin 12,
          0 < N_core_FCC G M 0 ∧ 0 < N_core_FCC G M (fccShiftVec e) ∧
          T_core_FCC T_inf G M 0 * N_core_FCC G M 0 = T_inf ∧
          T_core_FCC T_inf G M (fccShiftVec e) * N_core_FCC G M (fccShiftVec e) = T_inf ∧
          T_core_FCC T_inf G M (fccShiftVec e) < T_core_FCC T_inf G M 0))) := by
  have hNR := GravitationalRedshift_Schwarzschild_PoundRebka_E1Tick_And_FCC12Clock
  have hPL := PlancksLaw_BoseEinstein_TwoTTPolarizations_WienUVCutoff_And_StefanBoltzmannT4
  have hFCC_thermo := hPL.2.2
  have hfcc_card : Fintype.card FCC12 = 864 :=
    CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12.2.2.1.1.1
  have huRad_int : ∀ T : ℝ, 0 < T → (∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω) = uRad T := by
    intro T hT
    have hI := (hPL.2.1.2 (1 / T) (one_div_pos.mpr hT)).2.2.2
    rw [one_div_one_div] at hI
    exact hI
  refine ⟨⟨?_, ?_, ?_⟩, ⟨tolman_clausius_laws.1, tolman_clausius_laws.2, ?_⟩,
      ⟨fun {S} _ _ E1 T1 T2 N1 N2 hT1 hT2 hN1 hN2 =>
        tolman_gibbs_iff E1 T1 T2 N1 N2 hT1 hT2 hN1 hN2, ?_⟩,
      ⟨⟨green0FCC_zero_pos, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro T1 T2 N1 N2 ω1 hT1 hT2 hN1 hN2 hω1
    have hn_iff := tolman_nBose_iff T1 T2 N1 N2 ω1 hT1 hT2 hN1 hN2 hω1
    refine ⟨hn_iff, ?_⟩
    have hω2 : 0 < (N1 / N2) * ω1 := mul_pos (div_pos hN1 hN2) hω1
    have hPL1 := (hPL.1 (1 / T1) ω1 (one_div_pos.mpr hT1) hω1).2.2.2.1
    have hPL2 := (hPL.1 (1 / T2) ((N1 / N2) * ω1) (one_div_pos.mpr hT2) hω2).2.2.2.1
    have hu1 : uPlanck (1 / T1) ω1 / ω1 ^ 3 = (1 / Real.pi ^ 2) * nBose (1 / T1) ω1 := by
      unfold uPlanck; rw [hPL1]; field_simp [Real.pi_ne_zero, hω1.ne']
    have hu2 : uPlanck (1 / T2) ((N1 / N2) * ω1) / ((N1 / N2) * ω1) ^ 3 =
        (1 / Real.pi ^ 2) * nBose (1 / T2) ((N1 / N2) * ω1) := by
      unfold uPlanck; rw [hPL2]; field_simp [Real.pi_ne_zero, hω2.ne']
    rw [hu1, hu2]
    have hpi : (1 / Real.pi ^ 2) ≠ 0 := by positivity
    exact (mul_right_inj' hpi).trans hn_iff
  · intro T1 T2 N1 N2 hT1 hT2 hN1 hN2
    refine ⟨⟨fun h => (tolman_nBose_iff T1 T2 N1 N2 1 hT1 hT2 hN1 hN2 one_pos).mp (h 1 one_pos),
        fun htol ω1 hω1 => (tolman_nBose_iff T1 T2 N1 N2 ω1 hT1 hT2 hN1 hN2 hω1).mpr htol⟩,
      huRad_int T1 hT1, ?_, tolman_stefan_boltzmann_iff T1 T2 N1 N2 hT1 hT2 hN1 hN2, ?_⟩
    · rw [huRad_int T1 hT1, huRad_int T2 hT2]
      exact tolman_stefan_boltzmann_iff T1 T2 N1 N2 hT1 hT2 hN1 hN2
    · have hratio : ∀ N : ℝ, 0 < N → e1AlphaShare N / e1OmegaShare N = N ^ 2 := by
        intro N _
        unfold e1AlphaShare e1OmegaShare
        have hd : 0 < 1 + N ^ 2 := by positivity
        field_simp [hd.ne']
      rw [hratio N1 hN1, hratio N2 hN2]
      have hpos1 : 0 < T1 * N1 := mul_pos hT1 hN1
      have hpos2 : 0 < T2 * N2 := mul_pos hT2 hN2
      constructor
      · intro heq
        have hsq : (T1 * N1) ^ 2 = (T2 * N2) ^ 2 := by linarith
        have hfac : (T1 * N1 - T2 * N2) * (T1 * N1 + T2 * N2) = 0 := by linear_combination hsq
        have hsum : 0 < T1 * N1 + T2 * N2 := add_pos hpos1 hpos2
        linarith [(mul_eq_zero.mp hfac).resolve_right hsum.ne']
      · intro htol
        calc T1 ^ 2 * N1 ^ 2 = (T1 * N1) ^ 2 := by ring
          _ = (T2 * N2) ^ 2 := by rw [htol]
          _ = T2 ^ 2 * N2 ^ 2 := by ring
  · intro T_inf r_s r1 r2 hTinf hrs hr1 hr12
    have hr2 : r_s < r2 := lt_trans hr1 hr12
    have hred := hNR.1 r_s r1 r2 hrs hr1 hr2
    have hN1 : 0 < lapseSchw r_s r1 := hred.1
    have hN2 : 0 < lapseSchw r_s r2 := hred.2.1
    have hz_lt : zRatio r_s r1 r2 < 1 := (hred.2.2.1 hr12).1
    have hN_lt : lapseSchw r_s r1 < lapseSchw r_s r2 := by
      unfold zRatio at hz_lt
      exact (div_lt_one hN2).mp hz_lt
    let N1 := lapseSchw r_s r1
    let N2 := lapseSchw r_s r2
    let T1 := T_Schw_Tolman T_inf r_s r1
    let T2 := T_Schw_Tolman T_inf r_s r2
    have hTN1 : T1 * N1 = T_inf := by
      dsimp only [T1, N1, T_Schw_Tolman]; exact div_mul_cancel₀ T_inf hN1.ne'
    have hTN2 : T2 * N2 = T_inf := by
      dsimp only [T2, N2, T_Schw_Tolman]; exact div_mul_cancel₀ T_inf hN2.ne'
    have hT1_pos : 0 < T1 := div_pos hTinf hN1
    have hT2_pos : 0 < T2 := div_pos hTinf hN2
    have hT_lt : T2 < T1 := div_lt_div_of_pos_left hTinf hN1 hN_lt
    have hu1 : uRad T1 = (Real.pi ^ 2 / 15) * (T_inf / N1) ^ 4 := rfl
    have hu_inv : uRad T1 * N1 ^ 4 = uRad T_inf := by
      have hsb := (tolman_stefan_boltzmann_iff T1 T_inf N1 1 hT1_pos hTinf hN1 one_pos).mpr
        (by simpa [mul_one] using hTN1)
      simpa using hsb
    have hu_lt : uRad T2 < uRad T1 := by
      unfold uRad
      exact mul_lt_mul_of_pos_left (pow_four_lt_of_pos_lt hT2_pos hT_lt) (by positivity)
    refine ⟨hTN1, hTN2, hTN1.trans hTN2.symm, hT2_pos, hT_lt, hu1, hu_inv, hu_lt, fun ω1 hω1 => ?_⟩
    have hrat : ω1 * zRatio r_s r1 r2 = (N1 / N2) * ω1 := by
      dsimp only [N1, N2]; unfold zRatio; ring
    rw [hrat]
    exact (tolman_nBose_iff T1 T2 N1 N2 ω1 hT1_pos hT2_pos hN1 hN2 hω1).mpr (hTN1.trans hTN2.symm)
  · intro T1 T2 r_s r1 r2 hT1 hT2 hrs hr1 hr2
    have hred := hNR.1 r_s r1 r2 hrs hr1 hr2
    have hN1 := hred.1
    have hN2 := hred.2.1
    unfold zRatio
    constructor <;> intro h
    · have hrat : T2 / T1 = lapseSchw r_s r1 / lapseSchw r_s r2 := by linarith
      calc T1 * lapseSchw r_s r1 = T1 * lapseSchw r_s r2 * (lapseSchw r_s r1 / lapseSchw r_s r2) := by
            field_simp [hN2.ne']
        _ = T1 * lapseSchw r_s r2 * (T2 / T1) := by rw [← hrat]
        _ = T2 * lapseSchw r_s r2 := by field_simp [hT1.ne']
    · have hrat : T2 / T1 = lapseSchw r_s r1 / lapseSchw r_s r2 := by
        calc T2 / T1 = (T2 * lapseSchw r_s r2) / (T1 * lapseSchw r_s r2) := by
              field_simp [hT1.ne', hN2.ne']
          _ = (T1 * lapseSchw r_s r1) / (T1 * lapseSchw r_s r2) := by rw [← h]
          _ = lapseSchw r_s r1 / lapseSchw r_s r2 := by field_simp [hT1.ne', hN2.ne']
      linarith
  · intro T1 T2 N1 N2 ω1 hT1 hT2 hN1 hN2 hω1
    have ht := (tolman_gibbs_iff (![0, ω1] : Fin 2 → ℝ) T1 T2 N1 N2 hT1 hT2 hN1 hN2).2
      ⟨0, 1, by change (0 : ℝ) ≠ ω1; exact hω1.ne⟩
    have heq2 : (fun s : Fin 2 => (N1 / N2) * (![0, ω1] : Fin 2 → ℝ) s) =
        (![0, (N1 / N2) * ω1] : Fin 2 → ℝ) := by
      ext i
      rcases fin2_cases i with rfl | rfl <;> simp
    rw [heq2] at ht
    exact ht.1
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hfcc_card]
  · intro G M x
    unfold N_FCC_eps N_FCC Phi_FCC
    ring_nf
  · intro T_inf ε hTinf hε hε_ub
    have hgm_ub : 2 * (ε / 2) * 1 * green0FCC 0 < 1 := by
      have h1 : ε * green0FCC 0 < 1 := (lt_div_iff₀ green0FCC_zero_pos).mp hε_ub
      linarith
    have hN0_pos : 0 < N_FCC_eps ε 0 := by
      have h0 := (hNR.2.2.2.2.2.2 (ε / 2) 1 (by linarith) one_pos hgm_ub (fccShiftVec 0)
        (by intro h; have hv := congrArg Subtype.val h; exact absurd hv (by decide))).1
      exact h0
    have hNx_pos_and_lt : ∀ x : FCC12, 0 < N_FCC_eps ε x ∧ (x ≠ 0 → N_FCC_eps ε 0 < N_FCC_eps ε x) := by
      intro x
      by_cases hx : x = 0
      · subst hx; exact ⟨hN0_pos, fun h => absurd rfl h⟩
      · have h2 := hNR.2.2.2.2.2.2 (ε / 2) 1 (by linarith) one_pos hgm_ub x hx
        exact ⟨h2.2.1, fun _ => h2.2.2⟩
    have hT_all : ∀ x : FCC12,
        0 < N_FCC_eps ε x ∧ 0 < T_FCC T_inf ε x ∧ T_FCC T_inf ε x * N_FCC_eps ε x = T_inf := by
      intro x
      have hNx := (hNx_pos_and_lt x).1
      exact ⟨hNx, div_pos hTinf hNx, div_mul_cancel₀ T_inf hNx.ne'⟩
    refine ⟨hT_all, fun x hx => ?_⟩
    have hNx := (hNx_pos_and_lt x).1
    have hN_lt := (hNx_pos_and_lt x).2 hx
    have hT_lt : T_FCC T_inf ε x < T_FCC T_inf ε 0 :=
      div_lt_div_of_pos_left hTinf hN0_pos hN_lt
    have hTx_pos : 0 < T_FCC T_inf ε x := (hT_all x).2.1
    have hT0_pos : 0 < T_FCC T_inf ε 0 := (hT_all 0).2.1
    have hβ0_pos : 0 < 1 / T_FCC T_inf ε 0 := one_div_pos.mpr hT0_pos
    have hβ_lt : 1 / T_FCC T_inf ε 0 < 1 / T_FCC T_inf ε x :=
      one_div_lt_one_div_of_lt hTx_pos hT_lt
    exact ⟨hT_lt, hFCC_thermo.2.2.2.2 (1 / T_FCC T_inf ε 0) (1 / T_FCC T_inf ε x) hβ0_pos hβ_lt⟩
  · intro T_inf G M hTinf hG hM h2GM e
    have hc := hNR.2.2.2.2.2.1 G M hG hM h2GM e
    have h0_pos := hc.1
    have he_pos := hc.2.1
    have hlt := hc.2.2
    refine ⟨h0_pos, he_pos, div_mul_cancel₀ T_inf h0_pos.ne', div_mul_cancel₀ T_inf he_pos.ne', ?_⟩
    exact div_lt_div_of_pos_left hTinf h0_pos hlt


/-! ## §3 Combined Clean-Crystal Headline Theorem (`CRY-116`, `CRY-111`) -/

/-- **Combined Headline Theorem (`MaxwellsDemonAndTolman_SzilardLandauerCycle_And_GravitationalTolmanEquilibrium`, `CRY-116`, `CRY-111`):**
Unifies the complete 3-stage isothermal Maxwell's demon Szilard-Landauer cycle (mutual information
via `klDiv`, Helmholtz free energy, `W_net = W_ext - Q_erase ≤ 0`, and explicit `Bool`, `Even32` /
`cl10DemonSort`, and `FCC12` / `fccDemonSort` cycles) with all four clean-crystal derivations of
Tolman's gravitational thermal equilibrium law `T_1 * N_1 = T_2 * N_2` (Planck `nBose`/`uPlanck`/
Stefan-Boltzmann/`E_1`-share detailed balance, Clausius/Carnot heat engine, Gibbs-Boltzmann
invariance, and `FCC12` `864`-site core gravitational heating). -/
theorem MaxwellsDemonAndTolman_SzilardLandauerCycle_And_GravitationalTolmanEquilibrium :
    ((∀ {S M : Type} [Fintype S] [Fintype M] (ρ : S × M → ℝ),
        IsProbDist ρ →
        mutualInfo ρ = klDiv ρ (prodDist (marginalL ρ) (marginalR ρ)) ∧
        0 ≤ mutualInfo ρ ∧
        mutualInfo ρ ≤ shannonEntropy (marginalR ρ)) ∧
      (∀ {S M B : Type} [Fintype S] [Fintype M] [Fintype B]
          [DecidableEq S] [DecidableEq M] [Nonempty B]
          (pS0 : S → ℝ) (m0 : M) (E_B : B → ℝ) (β : ℝ) (σ : Equiv.Perm (S × M))
          (W_ext : ℝ) (ρ_MB1 : M × B → ℝ),
        IsProbDist pS0 → 0 < β →
        let ρ_SM1 := permMatrix5 σ *ᵥ prodDist pS0 (Pi.single m0 (1 : ℝ))
        W_ext ≤ (1 / β) * mutualInfo ρ_SM1 →
        IsProbDist ρ_MB1 →
        shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
        marginalL ρ_MB1 = Pi.single m0 (1 : ℝ) →
        let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
        (1 / β) * shannonEntropy (marginalR ρ_SM1) ≤ Q_erase ∧
        W_ext - Q_erase ≤ 0) ∧
      (Function.Injective cl10DemonSort ∧ Function.Injective fccDemonSort) ∧
      (∀ {B : Type} [Fintype B] [Nonempty B] (E_B : B → ℝ) (β : ℝ) (W_ext : ℝ)
        (ρ_MB1 : Even32 × B → ℝ),
        let pS0 : Even32 → ℝ := fun _ => (1 / 16 : ℝ)
        let e0 : Even32 := copy1EvenEquiv 0
        let ρ_SM1 := permMatrix5 even32DemonCopyPerm *ᵥ prodDist pS0 (Pi.single e0 (1 : ℝ))
        0 < β → W_ext ≤ (1 / β) * (4 * Real.log 2) → IsProbDist ρ_MB1 →
        shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
        marginalL ρ_MB1 = Pi.single e0 (1 : ℝ) →
        let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
        mutualInfo ρ_SM1 = 4 * Real.log 2 ∧ W_ext - Q_erase ≤ 0) ∧
      (∀ {B : Type} [Fintype B] [Nonempty B] (E_B : B → ℝ) (β : ℝ) (W_ext : ℝ)
        (ρ_MB1 : FCC12 × B → ℝ),
        let pS0 : FCC12 → ℝ := fun _ => (1 / 864 : ℝ)
        let ρ_SM1 := permMatrix5 fccDemonCopyPerm *ᵥ prodDist pS0 (Pi.single (0 : FCC12) (1 : ℝ))
        0 < β → W_ext ≤ (1 / β) * Real.log 864 → IsProbDist ρ_MB1 →
        shannonEntropy (prodDist (marginalR ρ_SM1) (gibbsDist E_B β)) ≤ shannonEntropy ρ_MB1 →
        marginalL ρ_MB1 = Pi.single (0 : FCC12) (1 : ℝ) →
        let Q_erase := meanEnergy (marginalR ρ_MB1) E_B - meanEnergy (gibbsDist E_B β) E_B
        mutualInfo ρ_SM1 = Real.log 864 ∧ W_ext - Q_erase ≤ 0)) ∧
    ((∀ T1 T2 N1 N2 ω1 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 → 0 < ω1 →
        (nBose (1 / T1) ω1 = nBose (1 / T2) ((N1 / N2) * ω1) ↔ T1 * N1 = T2 * N2) ∧
        (uRad T1 * N1 ^ 4 = uRad T2 * N2 ^ 4 ↔ T1 * N1 = T2 * N2) ∧
        (T1 ^ 2 * (e1AlphaShare N1 / e1OmegaShare N1) =
          T2 ^ 2 * (e1AlphaShare N2 / e1OmegaShare N2) ↔ T1 * N1 = T2 * N2)) ∧
      (∀ T1 T2 N1 N2 δQ1 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 → δQ1 ≠ 0 →
        (((N1 / N2) * δQ1) / T2 - δQ1 / T1 = 0 ↔ T1 * N1 = T2 * N2)) ∧
      (∀ T1 T2 N1 N2 ω1 : ℝ, 0 < T1 → 0 < T2 → 0 < N1 → 0 < N2 → 0 < ω1 →
        (gibbsDist (![0, ω1] : Fin 2 → ℝ) (1 / T1) =
          gibbsDist (![0, (N1 / N2) * ω1] : Fin 2 → ℝ) (1 / T2) ↔ T1 * N1 = T2 * N2)) ∧
      (∀ T_inf ε : ℝ, 0 < T_inf → 0 < ε → ε < 1 / green0FCC 0 →
        (∀ x : FCC12, T_FCC T_inf ε x * N_FCC_eps ε x = T_inf) ∧
        (∀ x : FCC12, x ≠ 0 →
          T_FCC T_inf ε x < T_FCC T_inf ε 0 ∧
          E_FCC12_thermal (1 / T_FCC T_inf ε x) < E_FCC12_thermal (1 / T_FCC T_inf ε 0)))) := by
  have h1 := MaxwellsDemon_FullSzilardCycle_LandauerBalance_And_CrystalSort
  have h2 := TolmansLaw_RadiativeDetailedBalance_Clausius_E1Shares_And_FCC12
  refine ⟨⟨?_, ?_, ⟨h1.2.2.2.2.2.1.1, h1.2.2.2.2.2.2.1⟩, ?_, ?_⟩, ⟨?_, ?_, h2.2.2.1.2, ?_⟩⟩
  · intro S M _ _ ρ hρ
    have hr := h1.1 ρ hρ
    exact ⟨hr.1, hr.2.1, hr.2.2.2.2.2⟩
  · intro S M B _ _ _ _ _ _ pS0 m0 E_B β σ W_ext ρ_MB1 hpS0 hβ ρ_SM1 hW hMB1 hHMB hmL Q_erase
    have hc := (h1.2.2.1 pS0 m0 E_B β σ hpS0 hβ).2.2.2.2.2.2 W_ext ρ_MB1 hW hMB1 hHMB hmL
    exact ⟨hc.2.1, hc.2.2.1⟩
  · intro B _ _ E_B β W_ext ρ_MB1 pS0 e0 ρ_SM1 hβ hW hMB1 hHMB hmL Q_erase
    have he := h1.2.2.2.2.2.1.2.2.2 E_B β W_ext ρ_MB1 hβ hW hMB1 hHMB hmL
    exact ⟨he.1.trans he.2.1, he.2.2.2⟩
  · intro B _ _ E_B β W_ext ρ_MB1 pS0 ρ_SM1 hβ hW hMB1 hHMB hmL Q_erase
    have hf := h1.2.2.2.2.2.2.2.2.2 E_B β W_ext ρ_MB1 hβ hW hMB1 hHMB hmL
    exact ⟨hf.1, hf.2.2⟩
  · intro T1 T2 N1 N2 ω1 hT1 hT2 hN1 hN2 hω1
    have ha := (h2.1.1 T1 T2 N1 N2 ω1 hT1 hT2 hN1 hN2 hω1).1
    have hb := (h2.1.2.1 T1 T2 N1 N2 hT1 hT2 hN1 hN2).2.2.2
    exact ⟨ha, hb.1, hb.2⟩
  · intro T1 T2 N1 N2 δQ1 hT1 hT2 hN1 hN2 hQ
    exact (h2.2.1.1 T1 T2 N1 N2 δQ1 hT1 hT2 hN1 hN2).2.1 hQ
  · intro T_inf ε hTinf hε hε_ub
    have hd := h2.2.2.2.2.2.1 T_inf ε hTinf hε hε_ub
    exact ⟨fun x => (hd.1 x).2.2, hd.2⟩

#print axioms MaxwellsDemon_FullSzilardCycle_LandauerBalance_And_CrystalSort
#print axioms TolmansLaw_RadiativeDetailedBalance_Clausius_E1Shares_And_FCC12

end Reached.MaxwellsDemonAndTolman

#print axioms Reached.MaxwellsDemonAndTolman.MaxwellsDemonAndTolman_SzilardLandauerCycle_And_GravitationalTolmanEquilibrium
