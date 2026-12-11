import Mathlib
import Physics.Particles.StandardModelBase

/-!
# Three Generations (`N_gen = 3`, `CRY-358`): 4-Way `3 + 1` lattice Alignment, `E_{13}` `Phi_8` Dynamic Split, and Chirality Obstruction

**Records:** CRY-436, CRY-457
**Shows:**
- Proves the main results (E8lit_symm, E8lit_mulVec_omega6, pair8_omega6_eq, E8_v5_three_plus_one_split, E8_E6xA2_four_embeddings_and_unique_omega6, E8_E6xA2_78_copy_assignment_vs_E7, E8_A2_78_weyl_permutes_three_copies, sE_linear) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ThreeGenerations

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.Particles.StandardModelBase

/-! ## §1 Three Generations: `omega6` 4-Way Split, `E_8 -> E_6 x A_2^{(7,8)}`, `E_{13}` `Phi_8` Dynamic Split, and `A_3^{fam}` Chirality Obstruction (`CRY-358`, BG §3B notes 1-2) -/

/-- Fundamental coweight `omega_6` of node `6` (`(C_8)^{-1} e_6`, Bourbaki order).
Notice mechanisms (i)-(iii) share `omega_6`, whereas mechanism (iv) (`E_{13}` `Phi_8`) is dynamically independent (`BG §3B note 1`). -/
def omega6 : Fin 8 → ℤ := ![6, 9, 12, 18, 15, 12, 8, 4]

theorem E8lit_symm : E8litᵀ = E8lit := by decide

theorem E8lit_mulVec_omega6 : E8lit *ᵥ omega6 = Pi.single 5 1 := by decide

/-- `pair8 omega6 r = r 5` (`v[5]`): the canonical `D_5`-blind ceiling / family direction. -/
theorem pair8_omega6_eq (r : Fin 8 → ℤ) : pair8 omega6 r = r 5 := by
  unfold pair8
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, E8lit_symm, E8lit_mulVec_omega6]
  simp only [dotProduct, Pi.single_apply]
  rw [Fin.sum_univ_eight]
  simp

/-- Exact `48 + 16` `v[5]` partition across `copy1..4` and across all `240` `E_8` roots (`CRY-358` mechanism i).
On `copy1..3`, `r 5 = +1`; on `copy4`, `r 5 = -3` (`+3` on `-copy4` in `Δ_+`); and across ALL `240` `E_8` roots,
the predicate `r 5 = 1` isolates the exact `48` roots `copy1 ++ copy2 ++ copy3` (`3 x 16` without `16bar`). -/
theorem E8_v5_three_plus_one_split :
    (∀ r ∈ copyList3, pair8 omega6 r = 1) ∧
    (∀ r ∈ EdgeAxes.copy4, pair8 omega6 r = -3) ∧
    (∀ r ∈ EdgeAxes.copy4.map Neg.neg, pair8 omega6 r = 3) ∧
    (e8Roots.filter (fun r => decide (pair8 omega6 r = 1))).length = 48 ∧
    (∀ r : Fin 8 → ℤ, r ∈ e8Roots → (pair8 omega6 r = 1 ↔ r ∈ copyList3)) ∧
    (e8Roots.filter (fun r => decide (pair8 omega6 r = -3))).length = 16 ∧
    (∀ r : Fin 8 → ℤ, r ∈ e8Roots → (pair8 omega6 r = -3 ↔ r ∈ EdgeAxes.copy4)) := by
  have h1 : ∀ r ∈ copyList3, r 5 = 1 := by decide +kernel
  have h4 : ∀ r ∈ EdgeAxes.copy4, r 5 = -3 := by decide +kernel
  have h4n : ∀ r ∈ EdgeAxes.copy4.map Neg.neg, r 5 = 3 := by decide +kernel
  have hf1 : (e8Roots.filter (fun r => decide (r 5 = 1))).length = 48 := by decide +kernel
  have hf3 : (e8Roots.filter (fun r => decide (r 5 = -3))).length = 16 := by decide +kernel
  have heq1 : ∀ r ∈ e8Roots, r 5 = 1 → r ∈ copyList3 := by decide +kernel
  have heq3 : ∀ r ∈ e8Roots, r 5 = -3 → r ∈ EdgeAxes.copy4 := by decide +kernel
  refine ⟨fun r hr => (pair8_omega6_eq r).trans (h1 r hr),
    fun r hr => (pair8_omega6_eq r).trans (h4 r hr),
    fun r hr => (pair8_omega6_eq r).trans (h4n r hr), ?_, ?_, ?_, ?_⟩
  · simpa only [pair8_omega6_eq] using hf1
  · intro r hr
    rw [pair8_omega6_eq]
    refine ⟨heq1 r hr, fun hc => h1 r hc⟩
  · simpa only [pair8_omega6_eq] using hf3
  · intro r hr
    rw [pair8_omega6_eq]
    refine ⟨heq3 r hr, fun hc => h4 r hc⟩

/-- Positive roots in `a3Roots12` (the `6` positive roots of the `D_5`-blind `A_3` subsystem in `E_8`). -/
def posA3Roots6 : List (Fin 8 → ℤ) :=
  a3Roots12.filter fun r => decide (0 < ∑ i : Fin 8, r i)

/-- The `4` distinct `A_2` simple-root pairs `(a, b)` inside `a3Roots12` (giving `4` `E_6 x A_2` embeddings in `E_8`). -/
def a2Subsystems4 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  posA3Roots6.flatMap fun a =>
    posA3Roots6.filterMap fun b =>
      if decide (pair8 a b = -1 ∧ rootKey32 a < rootKey32 b) then some (a, b) else none

def a2WeightsOf (a b r : Fin 8 → ℤ) : Fin 2 → ℤ := ![pair8 r a, pair8 r b]

def isA2TripleWeight (a b r : Fin 8 → ℤ) : Bool :=
  let w0 := pair8 r a
  let w1 := pair8 r b
  (w0 = -1 && w1 = 0) || (w0 = 1 && w1 = -1) || (w0 = 0 && w1 = 1)

def isA2AntiWeight (a b r : Fin 8 → ℤ) : Bool :=
  let w0 := pair8 r a
  let w1 := pair8 r b
  (w0 = 1 && w1 = 0) || (w0 = -1 && w1 = 1) || (w0 = 0 && w1 = -1)

theorem E8_E6xA2_four_embeddings_and_unique_omega6 :
    posA3Roots6.length = 6 ∧
    a2Subsystems4.length = 4 ∧
    (∀ p ∈ a2Subsystems4,
      (e8Roots.filter fun r => decide (pair8 r p.1 = 0 ∧ pair8 r p.2 = 0)).length = 72 ∧
      (e8Roots.filter fun r =>
        decide (r = p.1 ∨ r = p.2 ∨ r = p.1 + p.2 ∨
                r = -p.1 ∨ r = -p.2 ∨ r = -(p.1 + p.2))).length = 6 ∧
      (e8Roots.filter fun r => isA2TripleWeight p.1 p.2 r).length = 81 ∧
      (e8Roots.filter fun r => isA2AntiWeight p.1 p.2 r).length = 81 ∧
      (∀ d ∈ d5RootsList, pair8 d p.1 = 0 ∧ pair8 d p.2 = 0)) ∧
    ((Roof.node 6, Roof.node 7) ∈ a2Subsystems4 ∧
     ∀ p ∈ a2Subsystems4, (pair8 omega6 p.1 = 0 ∧ pair8 omega6 p.2 = 0) ↔ p = (Roof.node 6, Roof.node 7)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩⟩

/-- Canonical `E_6 x A_2^{(7,8)}` action on `copy1..4`: `copy1..3` sit in `(27, 3)` with weights
`(-1, 0), (1, -1), (0, 1)`, whereas `copy4` sits in `(78, 1)` (`weight (0, 0)` inside `E_6`),
contrasted with `E_7 = Storey 7` splitting `copy1..4` as `2 + 2` (`copy1, copy2 ⊆ Storey 7` vs `copy3, copy4`). -/
theorem E8_E6xA2_78_copy_assignment_vs_E7 :
    (∀ r ∈ EdgeAxes.copy1, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![-1, 0] ∧ isA2TripleWeight (Roof.node 6) (Roof.node 7) r = true) ∧
    (∀ r ∈ EdgeAxes.copy2, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![1, -1] ∧ isA2TripleWeight (Roof.node 6) (Roof.node 7) r = true) ∧
    (∀ r ∈ EdgeAxes.copy3, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![0, 1] ∧ isA2TripleWeight (Roof.node 6) (Roof.node 7) r = true) ∧
    (∀ r ∈ EdgeAxes.copy4, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![0, 0] ∧
      pair8 r (Roof.node 6) = 0 ∧ pair8 r (Roof.node 7) = 0) ∧
    (∀ r ∈ EdgeAxes.copy1 ++ EdgeAxes.copy2, r ∈ Storey 7) ∧
    (∀ r ∈ EdgeAxes.copy3 ++ EdgeAxes.copy4, r ∉ Storey 7) := by
  have hc1 : ∀ r ∈ EdgeAxes.copy1, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![-1, 0] ∧ isA2TripleWeight (Roof.node 6) (Roof.node 7) r = true := by decide +kernel
  have hc2 : ∀ r ∈ EdgeAxes.copy2, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![1, -1] ∧ isA2TripleWeight (Roof.node 6) (Roof.node 7) r = true := by decide +kernel
  have hc3 : ∀ r ∈ EdgeAxes.copy3, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![0, 1] ∧ isA2TripleWeight (Roof.node 6) (Roof.node 7) r = true := by decide +kernel
  have hc4 : ∀ r ∈ EdgeAxes.copy4, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![0, 0] ∧ pair8 r (Roof.node 6) = 0 ∧ pair8 r (Roof.node 7) = 0 := by decide +kernel
  have hs12 : ∀ r ∈ EdgeAxes.copy1 ++ EdgeAxes.copy2, r ∈ e8Roots ∧ r 7 = 0 := by decide +kernel
  have hs34 : ∀ r ∈ EdgeAxes.copy3 ++ EdgeAxes.copy4, r 7 ≠ 0 := by decide +kernel
  refine ⟨hc1, hc2, hc3, hc4, ?_, ?_⟩
  · intro r hr
    have ⟨hmem, hz⟩ := hs12 r hr
    refine ⟨(mem_e8Roots_iff_isRoot r).mp hmem, fun j hj => ?_⟩
    have hj7 : j = 7 := by ext; omega
    subst hj7; exact hz
  · intro r hr hst
    have h7 := ceiling_below 7 hst
    exact hs34 r hr h7

/-- Weyl generators `TitsShift.s8 6` and `TitsShift.s8 7` (`W(A_2^{(7,8)}) = S_3`) permute `{copy1, copy2, copy3}` while fixing `copy4`. -/
theorem E8_A2_78_weyl_permutes_three_copies :
    (∀ r ∈ EdgeAxes.copy1, TitsShift.s8 6 r ∈ EdgeAxes.copy2 ∧ TitsShift.s8 7 r ∈ EdgeAxes.copy1) ∧
    (∀ r ∈ EdgeAxes.copy2, TitsShift.s8 6 r ∈ EdgeAxes.copy1 ∧ TitsShift.s8 7 r ∈ EdgeAxes.copy3) ∧
    (∀ r ∈ EdgeAxes.copy3, TitsShift.s8 6 r ∈ EdgeAxes.copy3 ∧ TitsShift.s8 7 r ∈ EdgeAxes.copy2) ∧
    (∀ r ∈ EdgeAxes.copy4, TitsShift.s8 6 r ∈ EdgeAxes.copy4 ∧ TitsShift.s8 7 r ∈ EdgeAxes.copy4) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### `E_{13}` `Phi_8` Dynamic `3 + 1` Subspace on `cartanE 13` (BG §3B note 1) -/

/-- Exact integer `4D` basis `B0_Phi8` of `E_{13}`'s `Phi_8` eigenspace (`ker(T13^4 + I)`).
Its last `4` coordinates (`j = 9, 10, 11, 12`) form the `4 x 4` identity matrix, and `j = 5` (node `6`) vanishes identically. -/
def B0_Phi8 : Fin 4 → Fin 13 → ℤ :=
  ![ ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
     ![ 0, 0,-1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
     ![ 1, 0, 0,-1, 0, 0, 0, 1, 0, 0, 0, 1, 0],
     ![ 0,-1, 1, 0,-1, 0, 1, 0, 0, 0, 0, 0, 1] ]

def B0_Phi8_Q (a : Fin 4) (i : Fin 13) : ℚ := (B0_Phi8 a i : ℚ)

/-- Canonical bipartite Coxeter ordering on `E_{13}`: `F = [1, 2, 4, 6, 8, 10, 12]` then `G = [0, 3, 5, 7, 9, 11]`. -/
def coxeterOrder13 : List (Fin 13) :=
  [1, 2, 4, 6, 8, 10, 12, 0, 3, 5, 7, 9, 11]

def T13_bip (v : Fin 13 → ℤ) : Fin 13 → ℤ :=
  coxeterOrder13.foldl (fun u k => sE 13 k u) v

/-- Explicit `13 x 13` integer matrix of `T13_bip` (`T13_mat *ᵥ eVec 13 j = T13_bip (eVec 13 j)`). -/
def T13_mat : Matrix (Fin 13) (Fin 13) ℤ :=
  Matrix.of fun i j => T13_bip (eVec 13 j) i

def Phi8_mat13 : Matrix (Fin 13) (Fin 13) ℤ := T13_mat ^ 4 + 1

def T_Phi8_mat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -2, 2, 0;
     1, -1, 1, 0;
     1, -1, 1, -1;
     0,  0, 1, -1]

def G0_Phi8 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 4, -3, -2,  1;
     -3,  6, -2, -2;
     -2, -2,  8, -4;
      1, -2, -4, 10]

/-- `M0_num = 196 * G0_Phi8^{-1}` (exact integer inverse numerator). -/
def M0_num : Matrix (Fin 4) (Fin 4) ℤ :=
  !![280, 224, 168, 84;
     224, 224, 154, 84;
     168, 154, 140, 70;
      84,  84,  70, 56]

/-- Unimodular `9 x 13` left inverse of the first `9` columns of `Phi8_mat13`. -/
def L9_Phi8 : Matrix (Fin 9) (Fin 13) ℤ :=
  !![ 1,  1,  0, -1,  0,  0,  0,  0,  1, 0, 0, 0, 0;
     -1,  1,  0,  0,  1, -1,  0,  0,  0, 0, 0, 0, 0;
      0,  0,  2, -1,  0,  0,  1, -1,  0, 0, 0, 0, 0;
     -1,  0,  1,  0,  1, -1,  1, -1,  0, 0, 0, 0, 0;
      0,  1,  0, -1,  2, -1,  0,  0,  0, 0, 0, 0, 0;
      0,  1,  0, -1,  1,  0,  0,  0,  0, 0, 0, 0, 0;
      0,  0,  1, -1,  0,  0,  1,  0,  0, 0, 0, 0, 0;
      0,  0,  1, -1,  0,  0,  0,  1,  0, 0, 0, 0, 0;
     -1,  0,  0,  0,  0,  0,  0,  0,  1, 0, 0, 0, 0]

lemma sE_linear {n : ℕ} (k : Fin n) (u v : Fin n → ℤ) :
    sE n k (u + v) = sE n k u + sE n k v := by
  ext i
  simp only [sE, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    pairE, dotProduct, add_mul, Finset.sum_add_distrib]
  ring

lemma sE_smul {n : ℕ} (k : Fin n) (c : ℤ) (v : Fin n → ℤ) :
    sE n k (c • v) = c • sE n k v := by
  ext i
  simp only [sE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairE, dotProduct,
    mul_assoc, ← Finset.mul_sum]
  ring

lemma T13_bip_eq_mulVec (v : Fin 13 → ℤ) : T13_bip v = T13_mat *ᵥ v := by
  have hfold : ∀ (L : List (Fin 13)) (x y : Fin 13 → ℤ) (c : ℤ),
      L.foldl (fun u k => sE 13 k u) (x + c • y) =
        L.foldl (fun u k => sE 13 k u) x + c • L.foldl (fun u k => sE 13 k u) y := by
    intro L
    induction L with
    | nil => intro x y c; rfl
    | cons k ks ih =>
      intro x y c
      simp only [List.foldl_cons, sE_linear, sE_smul]
      exact ih (sE 13 k x) (sE 13 k y) c
  have hzero : ∀ (L : List (Fin 13)), L.foldl (fun u k => sE 13 k u) 0 = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.foldl_cons]
      have hs0 : sE 13 k 0 = 0 := by
        ext i; simp [sE, pairE]
      rw [hs0]; exact ih
  have hv : v = ∑ j : Fin 13, v j • eVec 13 j := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i
      (fun j _ hj => by simp [if_neg (Ne.symm hj)])
      (fun hi => (hi (Finset.mem_univ i)).elim), if_pos rfl]
  have hsum : ∀ (S : Finset (Fin 13)) (f : Fin 13 → ℤ),
      T13_bip (∑ j ∈ S, f j • eVec 13 j) = ∑ j ∈ S, f j • T13_bip (eVec 13 j) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hzero coxeterOrder13
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      unfold T13_bip at ih ⊢
      rw [add_comm (f j • eVec 13 j), hfold, ih, add_comm]
  conv_lhs => rw [hv]
  rw [hsum Finset.univ v]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, T13_mat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Universal Weyl invariance of `pairE` on `E_n` (`pairE n (sE n k u) (sE n k v) = pairE n u v`). -/
theorem sE_preserves_pairE (n : ℕ) (k : Fin n) (u v : Fin n → ℤ) :
    pairE n (sE n k u) (sE n k v) = pairE n u v := by
  have hdiag : pairE n (eVec n k) (eVec n k) = 2 := by
    unfold pairE eVec
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_eq_single k (fun x _ hx => by simp [hx])
      (fun hk => (hk (Finset.mem_univ k)).elim)]
    simp only [Pi.single_eq_same, one_mul]
    rw [Finset.sum_eq_single k (fun x _ hx => by simp [hx])
      (fun hk => (hk (Finset.mem_univ k)).elim)]
    simp only [Pi.single_eq_same, mul_one]
    exact cartanE_diag n k
  have hlinL : ∀ a b c : Fin n → ℤ, pairE n (a - b) c = pairE n a c - pairE n b c := by
    intro a b c; simp only [pairE, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hlinR : ∀ a b c : Fin n → ℤ, pairE n a (b - c) = pairE n a b - pairE n a c := by
    intro a b c; simp only [pairE, Matrix.mulVec_sub, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hsmL : ∀ (s : ℤ) (a b : Fin n → ℤ), pairE n (s • a) b = s * pairE n a b := by
    intro s a b; simp only [pairE, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hsmR : ∀ (s : ℤ) (a b : Fin n → ℤ), pairE n a (s • b) = s * pairE n a b := by
    intro s a b; simp only [pairE, Matrix.mulVec_smul, dotProduct, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
  unfold sE
  rw [hlinL, hlinR, hlinR, hsmL, hsmR, hsmL, hsmR, hdiag]
  rw [pairE_symm n u (eVec n k), pairE_symm n v (eVec n k)]
  ring

theorem T13_bip_preserves_pairE (u v : Fin 13 → ℤ) :
    pairE 13 (T13_bip u) (T13_bip v) = pairE 13 u v := by
  have hf : ∀ (L : List (Fin 13)) (x y : Fin 13 → ℤ),
      pairE 13 (L.foldl (fun a k => sE 13 k a) x) (L.foldl (fun a k => sE 13 k a) y) =
        pairE 13 x y := by
    intro L
    induction L with
    | nil => intro x y; rfl
    | cons k ks ih =>
      intro x y
      simp only [List.foldl_cons]
      rw [ih, sE_preserves_pairE]
  exact hf coxeterOrder13 u v

theorem E13_Phi8_basis_gram_and_ker :
    T_Phi8_mat ^ 4 = -1 ∧
    (∀ j : Fin 4, T13_mat *ᵥ B0_Phi8 j = ∑ i : Fin 4, T_Phi8_mat i j • B0_Phi8 i) ∧
    (∀ a : Fin 4, Phi8_mat13 *ᵥ B0_Phi8 a = 0) ∧
    (Matrix.of (fun i j => pairE 13 (B0_Phi8 i) (B0_Phi8 j)) = G0_Phi8 ∧
     G0_Phi8.det = 196 ∧ G0_Phi8 * M0_num = (196 : ℤ) • 1) ∧
    (L9_Phi8 * Phi8_mat13.submatrix id (Fin.castLE (by norm_num : 9 ≤ 13)) = 1) ∧
    (∀ a : Fin 4, B0_Phi8 a 5 = 0 ∧ pairE 13 (B0_Phi8 a) (eVec 13 5) = 0 ∧ sE 13 5 (B0_Phi8 a) = B0_Phi8 a) ∧
    (∀ j : Fin 13, (∀ a : Fin 4, B0_Phi8 a j = 0) ↔ j = 5) ∧
    Module.finrank ℚ (LinearMap.ker (Phi8_mat13.map (Int.cast : ℤ → ℚ)).mulVecLin) = 4 := by
  have hT4 : T_Phi8_mat ^ 4 = -1 := by decide +kernel
  have hact : ∀ j : Fin 4, T13_mat *ᵥ B0_Phi8 j = ∑ i : Fin 4, T_Phi8_mat i j • B0_Phi8 i := by
    decide +kernel
  have hphiB : ∀ a : Fin 4, Phi8_mat13 *ᵥ B0_Phi8 a = 0 := by decide +kernel
  have hG : Matrix.of (fun i j => pairE 13 (B0_Phi8 i) (B0_Phi8 j)) = G0_Phi8 := by decide +kernel
  have hGdet : G0_Phi8.det = 196 := by decide +kernel
  have hGM : G0_Phi8 * M0_num = (196 : ℤ) • 1 := by decide +kernel
  have hL9 : L9_Phi8 * Phi8_mat13.submatrix id (Fin.castLE (by norm_num : 9 ≤ 13)) = 1 := by decide +kernel
  have hnode6 : ∀ a : Fin 4, B0_Phi8 a 5 = 0 ∧ pairE 13 (B0_Phi8 a) (eVec 13 5) = 0 ∧ sE 13 5 (B0_Phi8 a) = B0_Phi8 a := by
    decide +kernel
  have hzero : ∀ j : Fin 13, (∀ a : Fin 4, B0_Phi8 a j = 0) ↔ j = 5 := by decide +kernel
  have htail : ∀ a b : Fin 4, B0_Phi8 a ⟨b.val + 9, by omega⟩ = if a = b then 1 else 0 := by
    decide +kernel
  have hIndep : LinearIndependent ℚ B0_Phi8_Q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hb := congrFun hc ⟨b.val + 9, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, B0_Phi8_Q] at hb
    have hsum : (∑ a : Fin 4, c a * (B0_Phi8 a ⟨b.val + 9, by omega⟩ : ℚ)) = c b := by
      refine (Finset.sum_eq_single b ?_ ?_).trans ?_
      · intro a _ hab
        rw [htail a b, if_neg hab]; norm_num
      · intro hbmem; exact (hbmem (Finset.mem_univ b)).elim
      · rw [htail b b, if_pos rfl]; norm_num
    rw [hsum] at hb
    exact hb
  have hker_eq : LinearMap.ker (Phi8_mat13.map (Int.cast : ℤ → ℚ)).mulVecLin =
      Submodule.span ℚ (Set.range B0_Phi8_Q) := by
    have hPhiQ_B : ∀ a : Fin 4, (Phi8_mat13.map (Int.cast : ℤ → ℚ)) *ᵥ B0_Phi8_Q a = 0 := by
      intro a
      have hcast : B0_Phi8_Q a = (Int.cast : ℤ → ℚ) ∘ B0_Phi8 a := rfl
      ext i
      have hi := congrFun (hphiB a) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, B0_Phi8_Q, Pi.zero_apply] at hi ⊢
      exact_mod_cast hi
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      let w : Fin 13 → ℚ := v - ∑ a : Fin 4, v ⟨a.val + 9, by omega⟩ • B0_Phi8_Q a
      have hw_ker : (Phi8_mat13.map (Int.cast : ℤ → ℚ)) *ᵥ w = 0 := by
        dsimp only [w]
        rw [Matrix.mulVec_sub, hv, zero_sub]
        have hsum_zero : (Phi8_mat13.map (Int.cast : ℤ → ℚ)) *ᵥ
            (∑ a : Fin 4, v ⟨a.val + 9, by omega⟩ • B0_Phi8_Q a) = 0 := by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [Matrix.mulVec_smul, hPhiQ_B a, smul_zero]
        rw [hsum_zero, neg_zero]
      have hw_tail : ∀ b : Fin 4, w ⟨b.val + 9, by omega⟩ = 0 := by
        intro b
        dsimp only [w]
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B0_Phi8_Q]
        have hsum : (∑ a : Fin 4, v ⟨a.val + 9, by omega⟩ * (B0_Phi8 a ⟨b.val + 9, by omega⟩ : ℚ)) =
            v ⟨b.val + 9, by omega⟩ := by
          refine (Finset.sum_eq_single b ?_ ?_).trans ?_
          · intro a _ hab; rw [htail a b, if_neg hab]; norm_num
          · intro hbmem; exact (hbmem (Finset.mem_univ b)).elim
          · rw [htail b b, if_pos rfl]; norm_num
        rw [hsum, sub_self]
      let w9 : Fin 9 → ℚ := fun j => w (Fin.castLE (by norm_num : 9 ≤ 13) j)
      have hsplit : (Phi8_mat13.map (Int.cast : ℤ → ℚ)) *ᵥ w =
          (Phi8_mat13.submatrix id (Fin.castLE (by norm_num : 9 ≤ 13))).map (Int.cast : ℤ → ℚ) *ᵥ w9 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
        have hdecomp : ∀ (f : Fin 13 → ℚ),
            (∑ j : Fin 13, f j) = (∑ j : Fin 9, f (Fin.castLE (by norm_num : 9 ≤ 13) j)) +
              (∑ b : Fin 4, f ⟨b.val + 9, by omega⟩) := by
          intro f
          rw [show (∑ j : Fin 13, f j) = ∑ j : Fin (9 + 4), f j from rfl, Fin.sum_univ_add]
          congr 1
        rw [hdecomp]
        have htail_sum : (∑ b : Fin 4, (Phi8_mat13 i ⟨b.val + 9, by omega⟩ : ℚ) * w ⟨b.val + 9, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun b _ => by rw [hw_tail b, mul_zero]
        rw [htail_sum, add_zero]
      rw [hsplit] at hw_ker
      have hL9Q : (L9_Phi8.map (Int.cast : ℤ → ℚ)) *
          ((Phi8_mat13.submatrix id (Fin.castLE (by norm_num : 9 ≤ 13))).map (Int.cast : ℤ → ℚ)) = 1 := by
        ext i j
        have hij := congrFun (congrFun hL9 i) j
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
        exact_mod_cast hij
      have hw9_zero : w9 = 0 := by
        have hmul := congrArg ((L9_Phi8.map (Int.cast : ℤ → ℚ)) *ᵥ ·) hw_ker
        rw [Matrix.mulVec_mulVec, hL9Q, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        exact hmul
      have hw_zero : w = 0 := by
        ext i
        rcases Nat.lt_or_ge i.val 9 with hi | hi
        · have hi9 := congrFun hw9_zero ⟨i.val, hi⟩
          exact hi9
        · have heq : (⟨(⟨i.val - 9, by omega⟩ : Fin 4).val + 9, by omega⟩ : Fin 13) = i := by
            ext; simp; omega
          rw [← heq]
          exact hw_tail ⟨i.val - 9, by omega⟩
      have hv_eq : v = ∑ a : Fin 4, v ⟨a.val + 9, by omega⟩ • B0_Phi8_Q a := sub_eq_zero.mp hw_zero
      rw [hv_eq]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
    · intro hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Matrix.mulVec_smul, hPhiQ_B a, smul_zero]
  have hfinrank : Module.finrank ℚ (LinearMap.ker (Phi8_mat13.map (Int.cast : ℤ → ℚ)).mulVecLin) = 4 := by
    rw [hker_eq, finrank_span_eq_card hIndep, Fintype.card_fin]
  exact ⟨hT4, hact, hphiB, ⟨hG, hGdet, hGM⟩, hL9, hnode6, hzero, hfinrank⟩

/-- Embed an `E_8` vector into `E_{13}` (`0` on nodes `9..13`). -/
def embed13 (r : Fin 8 → ℤ) : Fin 13 → ℤ :=
  fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0

/-- Exact integer numerator `196 * ‖P_{Phi8}(r)‖^2` on `B0_Phi8`: `pᵀ M0_num p` where `p_a = pairE 13 (B0_Phi8 a) (embed13 r)`. -/
def phi8NormNum (r : Fin 8 → ℤ) : ℤ :=
  let p : Fin 4 → ℤ := fun a => pairE 13 (B0_Phi8 a) (embed13 r)
  p ⬝ᵥ (M0_num *ᵥ p)

def phi8NormQ (r : Fin 8 → ℤ) : ℚ := (phi8NormNum r : ℚ) / 196

/-- Exact `E_{13}` `Phi_8` Euclidean norm identity: `phi8NormQ r` equals the invariant Gram form
`c ⬝ᵥ (G0_Q *ᵥ c)` of the orthogonal projection `∑ a, c a • B0_Phi8_Q a` onto `Phi_8`. -/
theorem phi8NormQ_eq_gram_proj (r : Fin 8 → ℤ) :
    let p : Fin 4 → ℚ := fun a => (pairE 13 (B0_Phi8 a) (embed13 r) : ℚ)
    let c : Fin 4 → ℚ := ((196 : ℚ)⁻¹) • ((M0_num.map (Int.cast : ℤ → ℚ)) *ᵥ p)
    c ⬝ᵥ ((G0_Phi8.map (Int.cast : ℤ → ℚ)) *ᵥ c) = phi8NormQ r := by
  intro p c
  have hGM_Q : (G0_Phi8.map (Int.cast : ℤ → ℚ)) * (M0_num.map (Int.cast : ℤ → ℚ)) = (196 : ℚ) • 1 := by
    ext i j
    have hij := congrFun (congrFun E13_Phi8_basis_gram_and_ker.2.2.2.1.2.2 i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
    exact_mod_cast hij
  have hGc : (G0_Phi8.map (Int.cast : ℤ → ℚ)) *ᵥ c = p := by
    dsimp only [c]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGM_Q, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [hGc]
  dsimp only [c, phi8NormQ, phi8NormNum]
  simp only [smul_dotProduct, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, p]
  push_cast
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Exact `E_{13}` `Phi_8` `5/7` (`1` zero) vs `11/7` (`0` zeros) dynamic separation of `copy1..3` vs `copy4`. -/
theorem E13_Phi8_copy_projection_split :
    ((EdgeAxes.copy1.map phi8NormQ).sum / 16 = 5 / 7 ∧
      EdgeAxes.copy1.countP (fun r => decide (phi8NormNum r = 0)) = 1) ∧
    ((EdgeAxes.copy2.map phi8NormQ).sum / 16 = 5 / 7 ∧
      EdgeAxes.copy2.countP (fun r => decide (phi8NormNum r = 0)) = 1) ∧
    ((EdgeAxes.copy3.map phi8NormQ).sum / 16 = 5 / 7 ∧
      EdgeAxes.copy3.countP (fun r => decide (phi8NormNum r = 0)) = 1) ∧
    ((EdgeAxes.copy4.map phi8NormQ).sum / 16 = 11 / 7 ∧
      EdgeAxes.copy4.countP (fun r => decide (phi8NormNum r = 0)) = 0) := by
  have hsum_eq : ∀ L : List (Fin 8 → ℤ),
      (L.map phi8NormQ).sum = ((L.map phi8NormNum).sum : ℚ) / 196 := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, phi8NormQ]
      push_cast; ring
  have hs1 : (EdgeAxes.copy1.map phi8NormNum).sum = 2240 := by decide +kernel
  have hz1 : EdgeAxes.copy1.countP (fun r => decide (phi8NormNum r = 0)) = 1 := by decide +kernel
  have hs2 : (EdgeAxes.copy2.map phi8NormNum).sum = 2240 := by decide +kernel
  have hz2 : EdgeAxes.copy2.countP (fun r => decide (phi8NormNum r = 0)) = 1 := by decide +kernel
  have hs3 : (EdgeAxes.copy3.map phi8NormNum).sum = 2240 := by decide +kernel
  have hz3 : EdgeAxes.copy3.countP (fun r => decide (phi8NormNum r = 0)) = 1 := by decide +kernel
  have hs4 : (EdgeAxes.copy4.map phi8NormNum).sum = 4928 := by decide +kernel
  have hz4 : EdgeAxes.copy4.countP (fun r => decide (phi8NormNum r = 0)) = 0 := by decide +kernel
  refine ⟨⟨?_, hz1⟩, ⟨?_, hz2⟩, ⟨?_, hz3⟩, ⟨?_, hz4⟩⟩
  · rw [hsum_eq, hs1]; norm_num
  · rw [hsum_eq, hs2]; norm_num
  · rw [hsum_eq, hs3]; norm_num
  · rw [hsum_eq, hs4]; norm_num

/-! ### `A_3^{fam}` Zero-Sum Chirality Obstruction (`CRY-358`, BG §3B note 2) -/

/-- Exact `(r 5, r 6, r 7)` family weight vectors of `copy1..4` in `ℝ^3`. -/
def famVec : Fin 4 → (Fin 3 → ℝ) :=
  ![ ![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![-3, -2, -1] ]

theorem famVec_sum_zero : famVec 0 + famVec 1 + famVec 2 + famVec 3 = 0 := by
  ext i
  fin_cases i <;>
    simp [famVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Universal `A_3^{fam}` chirality obstruction: for EVERY `f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ`, it is
impossible to have all `4` copies strictly positive OR `3` strictly positive and `1` zero (`CRY-358`, `BG §3B note 2`). -/
theorem famVec_real_linear_obstruction (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    (¬ ∀ i : Fin 4, 0 < f (famVec i)) ∧
    (∀ d : Fin 4, ¬ ((∀ i : Fin 4, i ≠ d → 0 < f (famVec i)) ∧ f (famVec d) = 0)) := by
  have hsum : f (famVec 0) + f (famVec 1) + f (famVec 2) + f (famVec 3) = 0 := by
    calc f (famVec 0) + f (famVec 1) + f (famVec 2) + f (famVec 3)
        = f (famVec 0 + famVec 1 + famVec 2 + famVec 3) := by simp only [map_add]
    _ = f 0 := by rw [famVec_sum_zero]
    _ = 0 := f.map_zero
  constructor
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    linarith
  · intro d ⟨hpos, hzero⟩
    fin_cases d
    · have h1 := hpos 1 (by decide); have h2 := hpos 2 (by decide); have h3 := hpos 3 (by decide)
      change f (famVec 0) = 0 at hzero; linarith
    · have h0 := hpos 0 (by decide); have h2 := hpos 2 (by decide); have h3 := hpos 3 (by decide)
      change f (famVec 1) = 0 at hzero; linarith
    · have h0 := hpos 0 (by decide); have h1 := hpos 1 (by decide); have h3 := hpos 3 (by decide)
      change f (famVec 2) = 0 at hzero; linarith
    · have h0 := hpos 0 (by decide); have h1 := hpos 1 (by decide); have h2 := hpos 2 (by decide)
      change f (famVec 3) = 0 at hzero; linarith

/-- **Headline Theorem 1 (`ThreeGenerations_FourWaySplit_E13Phi8_And_ChiralityObstruction`, `CRY-358`, `shape, not a result`):**
Combines all four clean-crystal `N_gen = 3`
mechanisms (`omega_6` `v[5]` split, `E_8 -> E_6 x A_2^{(7,8)}` root partition, `E_{13}` `Phi_8` dynamic `5/7 vs 11/7` split,
and `A_3^{fam}` universal zero-sum chirality obstruction), incorporating Hostile Read BG §3B notes 1-2. -/
theorem ThreeGenerations_FourWaySplit_E13Phi8_And_ChiralityObstruction :
    (pair8 omega6 (Roof.node 5) = 1 ∧ (∀ r : Fin 8 → ℤ, pair8 omega6 r = r 5) ∧
      (∀ r ∈ copyList3, pair8 omega6 r = 1) ∧
      (∀ r ∈ EdgeAxes.copy4, pair8 omega6 r = -3) ∧
      (∀ r ∈ EdgeAxes.copy4.map Neg.neg, pair8 omega6 r = 3) ∧
      (e8Roots.filter (fun r => decide (pair8 omega6 r = 1))).length = 48 ∧
      (∀ r ∈ e8Roots, pair8 omega6 r = 1 ↔ r ∈ copyList3) ∧
      (e8Roots.filter (fun r => decide (pair8 omega6 r = -3))).length = 16) ∧
    (a2Subsystems4.length = 4 ∧
      (∀ p ∈ a2Subsystems4,
        (e8Roots.filter fun r => decide (pair8 r p.1 = 0 ∧ pair8 r p.2 = 0)).length = 72 ∧
        (e8Roots.filter fun r => isA2TripleWeight p.1 p.2 r).length = 81 ∧
        (e8Roots.filter fun r => isA2AntiWeight p.1 p.2 r).length = 81 ∧
        (∀ d ∈ d5RootsList, pair8 d p.1 = 0 ∧ pair8 d p.2 = 0)) ∧
      ((Roof.node 6, Roof.node 7) ∈ a2Subsystems4 ∧
        ∀ p ∈ a2Subsystems4, (pair8 omega6 p.1 = 0 ∧ pair8 omega6 p.2 = 0) ↔ p = (Roof.node 6, Roof.node 7)) ∧
      (∀ r ∈ EdgeAxes.copy1, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![-1, 0]) ∧
      (∀ r ∈ EdgeAxes.copy2, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![1, -1]) ∧
      (∀ r ∈ EdgeAxes.copy3, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![0, 1]) ∧
      (∀ r ∈ EdgeAxes.copy4, a2WeightsOf (Roof.node 6) (Roof.node 7) r = ![0, 0]) ∧
      (∀ r ∈ EdgeAxes.copy1 ++ EdgeAxes.copy2, r ∈ Storey 7) ∧
      (∀ r ∈ EdgeAxes.copy3 ++ EdgeAxes.copy4, r ∉ Storey 7) ∧
      ((∀ r ∈ EdgeAxes.copy1, TitsShift.s8 6 r ∈ EdgeAxes.copy2 ∧ TitsShift.s8 7 r ∈ EdgeAxes.copy1) ∧
       (∀ r ∈ EdgeAxes.copy2, TitsShift.s8 6 r ∈ EdgeAxes.copy1 ∧ TitsShift.s8 7 r ∈ EdgeAxes.copy3) ∧
       (∀ r ∈ EdgeAxes.copy3, TitsShift.s8 6 r ∈ EdgeAxes.copy3 ∧ TitsShift.s8 7 r ∈ EdgeAxes.copy2) ∧
       (∀ r ∈ EdgeAxes.copy4, TitsShift.s8 6 r ∈ EdgeAxes.copy4 ∧ TitsShift.s8 7 r ∈ EdgeAxes.copy4))) ∧
    (T_Phi8_mat ^ 4 = -1 ∧ G0_Phi8.det = 196 ∧ G0_Phi8 * M0_num = (196 : ℤ) • 1 ∧
      Module.finrank ℚ (LinearMap.ker (Phi8_mat13.map (Int.cast : ℤ → ℚ)).mulVecLin) = 4 ∧
      (∀ a : Fin 4, B0_Phi8 a 5 = 0 ∧ pairE 13 (B0_Phi8 a) (eVec 13 5) = 0 ∧ sE 13 5 (B0_Phi8 a) = B0_Phi8 a) ∧
      (∀ j : Fin 13, (∀ a : Fin 4, B0_Phi8 a j = 0) ↔ j = 5) ∧
      (∀ (k : Fin 13) (u v : Fin 13 → ℤ), pairE 13 (sE 13 k u) (sE 13 k v) = pairE 13 u v) ∧
      (∀ r : Fin 8 → ℤ,
        let p : Fin 4 → ℚ := fun a => (pairE 13 (B0_Phi8 a) (embed13 r) : ℚ)
        let c : Fin 4 → ℚ := ((196 : ℚ)⁻¹) • ((M0_num.map (Int.cast : ℤ → ℚ)) *ᵥ p)
        c ⬝ᵥ ((G0_Phi8.map (Int.cast : ℤ → ℚ)) *ᵥ c) = phi8NormQ r) ∧
      ((EdgeAxes.copy1.map phi8NormQ).sum / 16 = 5 / 7 ∧
        EdgeAxes.copy1.countP (fun r => decide (phi8NormNum r = 0)) = 1) ∧
      ((EdgeAxes.copy2.map phi8NormQ).sum / 16 = 5 / 7 ∧
        EdgeAxes.copy2.countP (fun r => decide (phi8NormNum r = 0)) = 1) ∧
      ((EdgeAxes.copy3.map phi8NormQ).sum / 16 = 5 / 7 ∧
        EdgeAxes.copy3.countP (fun r => decide (phi8NormNum r = 0)) = 1) ∧
      ((EdgeAxes.copy4.map phi8NormQ).sum / 16 = 11 / 7 ∧
        EdgeAxes.copy4.countP (fun r => decide (phi8NormNum r = 0)) = 0)) ∧
    (famVec 0 + famVec 1 + famVec 2 + famVec 3 = 0 ∧
      (∀ f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ,
        (¬ ∀ i : Fin 4, 0 < f (famVec i)) ∧
        (∀ d : Fin 4, ¬ ((∀ i : Fin 4, i ≠ d → 0 < f (famVec i)) ∧ f (famVec d) = 0))) ∧
      (∀ (phi : (Fin 8 → ℝ) →ₗ[ℝ] ℝ) (a b c d : Fin 4),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ r ∈ copyAt a ++ copyAt b ++ copyAt c, 0 < phi (intToReal r)) →
        ∃ m ∈ (copyAt d).map Neg.neg, 0 < phi (intToReal m))) := by
  rcases E8_v5_three_plus_one_split with ⟨h1a, h1b, h1c, h1d, h1e, h1f, _⟩
  rcases E8_E6xA2_four_embeddings_and_unique_omega6 with ⟨_, h2b, h2c, h2d⟩
  rcases E8_E6xA2_78_copy_assignment_vs_E7 with ⟨h3a, h3b, h3c, h3d, h3e, h3f⟩
  have h4 := E8_A2_78_weyl_permutes_three_copies
  rcases E13_Phi8_basis_gram_and_ker with ⟨h5a, _, _, ⟨_, h5det, h5GM⟩, _, h5n6, h5zero, h5rk⟩
  rcases E13_Phi8_copy_projection_split with ⟨h6a, h6b, h6c, h6d⟩
  have hnode : pair8 omega6 (Roof.node 5) = 1 := by
    rw [pair8_omega6_eq]; rfl
  refine ⟨⟨hnode, pair8_omega6_eq, h1a, h1b, h1c, h1d, h1e, h1f⟩,
    ⟨h2b, ?_, h2d, ?_, ?_, ?_, ?_, h3e, h3f, h4⟩,
    ⟨h5a, h5det, h5GM, h5rk, h5n6, h5zero,
      sE_preserves_pairE 13, phi8NormQ_eq_gram_proj, h6a, h6b, h6c, h6d⟩,
    ⟨famVec_sum_zero, famVec_real_linear_obstruction, ?_⟩⟩
  · intro p hp
    rcases h2c p hp with ⟨p1, _, p3, p4, p5⟩
    exact ⟨p1, p3, p4, p5⟩
  · intro r hr; exact (h3a r hr).1
  · intro r hr; exact (h3b r hr).1
  · intro r hr; exact (h3c r hr).1
  · intro r hr; exact (h3d r hr).1
  · intro phi a b c d hab hac had hbc hbd hcd hpos
    exact E8_RealLinear_Chiral_Mirror_Obstruction phi a b c d hab hac had hbc hbd hcd hpos

/-! ## §2 Exact `E_8` `copy4` Decoupling No-Go (`(10, 6)` Skew-Symmetry, Cross-Channel Vanishing, `(1, 15)` Tracelessness) & `E_{10}` Escape Channels (`D-P2`, `shape, not a result`) -/

/-- All `40` `(1, 2, +-1/2)` electroweak doublet roots inside `e8Roots`. -/
def ewDoublet40_TG : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r =>
    decide (pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 2) = 0 ∧
      (EdgeAxes.twoT3 r = 1 ∨ EdgeAxes.twoT3 r = -1) ∧
      (EdgeAxes.sixY r = 3 ∨ EdgeAxes.sixY r = -3))

/-- The `24` `(10, 6)` Higgs doublet roots inside `ewDoublet40_TG`. -/
def higgs24_TG : List (Fin 8 → ℤ) :=
  ewDoublet40_TG.filter fun r => decide ((r 5, r 6, r 7) ∈ tensTriples)

/-- The `6` neutral `Y = +1/2, T_3 = -1/2` Higgs roots inside `higgs24_TG`. -/
def higgsNeutralU6_TG : List (Fin 8 → ℤ) :=
  higgs24_TG.filter fun r => decide (EdgeAxes.twoT3 r = -1 ∧ EdgeAxes.sixY r = 3)

/-- The `6` neutral `Y = -1/2, T_3 = +1/2` Higgs roots inside `higgs24_TG`. -/
def higgsNeutralD6_TG : List (Fin 8 → ℤ) :=
  higgs24_TG.filter fun r => decide (EdgeAxes.twoT3 r = 1 ∧ EdgeAxes.sixY r = -3)

/-- All `12` neutral `(10, 6)` Higgs mediator roots (`6` `Y = +1/2` + `6` `Y = -1/2`). -/
def higgsNeutral12_TG : List (Fin 8 → ℤ) :=
  higgsNeutralU6_TG ++ higgsNeutralD6_TG

/-- Canonical `4 x 4` integer Yukawa coupling matrix of a neutral `(10, 6)` Higgs root `h`
across `copyAt 0..3` in the `D_5 x A_3`-equivariant `epsTits` basis (`yukawa4 h 0 1 + yukawa4 h 2 3`,
agreeing identically with the quark channel `yukawa4 h 4 5 + yukawa4 h 6 7` across `higgsNeutral12_TG`). -/
def higgsCopyMat4 (h : Fin 8 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  yukawa4 h 0 1 + yukawa4 h 2 3

/-- Pfaffian `M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2` of a `4 x 4` matrix. -/
def pfaffian4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

private lemma higgs_tg_census_chk :
    ewDoublet40_TG.length = 40 ∧ higgs24_TG.length = 24 ∧
    higgsNeutralU6_TG.length = 6 ∧ higgsNeutralD6_TG.length = 6 ∧
    higgsNeutral12_TG.length = 12 ∧
    higgsNeutralU6_TG = hNeutralU ∧ higgsNeutralD6_TG = hNeutralD := by
  decide +kernel

private lemma higgsCopyMat4_quark_eq_chk :
    (∀ h ∈ higgsNeutralU6_TG, yukawa4 h 0 1 = yukawa4 h 4 5 ∧ yukawa4 h 2 3 = 0 ∧ yukawa4 h 6 7 = 0) ∧
    (∀ h ∈ higgsNeutralD6_TG, yukawa4 h 2 3 = yukawa4 h 6 7 ∧ yukawa4 h 0 1 = 0 ∧ yukawa4 h 4 5 = 0) := by
  decide +kernel

private lemma higgsCopyMat4_skew_bool :
    ∀ h ∈ higgsNeutral12_TG,
      (∀ a b : Fin 4, higgsCopyMat4 h b a = -higgsCopyMat4 h a b) ∧
      (∀ i : Fin 4, higgsCopyMat4 h i i = 0) ∧
      ((List.finRange 4).flatMap fun i =>
        (List.finRange 4).filter fun j => decide (higgsCopyMat4 h i j ≠ 0)).length = 2 ∧
      pfaffian4 (higgsCopyMat4 h) = 0 ∧
      ((List.finRange 4).any fun i => (List.finRange 4).any fun j =>
        (decide (i < j ∧ higgsCopyMat4 h i j ≠ 0 ∧ higgsCopyMat4 h j i = -higgsCopyMat4 h i j) &&
         ((List.finRange 4).all fun a => (List.finRange 4).all fun b =>
           decide ((a = i ∧ b = j) ∨ (a = j ∧ b = i) ∨ higgsCopyMat4 h a b = 0)))) = true := by
  decide +kernel

private lemma higgsCopyMat4_skew_chk :
    ∀ h ∈ higgsNeutral12_TG,
      (higgsCopyMat4 h)ᵀ = -higgsCopyMat4 h ∧
      (∀ i : Fin 4, higgsCopyMat4 h i i = 0) ∧
      ((List.finRange 4).flatMap fun i =>
        (List.finRange 4).filter fun j => decide (higgsCopyMat4 h i j ≠ 0)).length = 2 ∧
      pfaffian4 (higgsCopyMat4 h) = 0 ∧
      (∃ i j : Fin 4, i < j ∧ higgsCopyMat4 h i j ≠ 0 ∧ higgsCopyMat4 h j i = -higgsCopyMat4 h i j ∧
        ∀ a b : Fin 4, (a = i ∧ b = j) ∨ (a = j ∧ b = i) ∨ higgsCopyMat4 h a b = 0) := by
  intro h hh
  rcases higgsCopyMat4_skew_bool h hh with ⟨hsk, hd, hcnt, hpf, hex⟩
  refine ⟨?_, hd, hcnt, hpf, ?_⟩
  · ext a b
    exact hsk a b
  · rcases List.any_eq_true.mp hex with ⟨i, _, hi⟩
    rcases List.any_eq_true.mp hi with ⟨j, _, hij⟩
    rcases Bool.and_eq_true_iff.mp hij with ⟨h1, h2⟩
    rcases of_decide_eq_true h1 with ⟨hlt, hnz, hneg⟩
    refine ⟨i, j, hlt, hnz, hneg, fun a b => ?_⟩
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp h2 a (List.mem_finRange a)) b (List.mem_finRange b))

private lemma higgsCopyMat4_qv5_split_bool :
    (higgsNeutral12_TG.filter fun h => decide (pair8 omega6 h = 2)).length = 6 ∧
    (higgsNeutral12_TG.filter fun h => decide (pair8 omega6 h = -2)).length = 6 ∧
    (∀ h ∈ higgsNeutral12_TG, pair8 omega6 h = 2 ∨ pair8 omega6 h = -2) ∧
    (∀ h ∈ higgsNeutral12_TG, pair8 omega6 h = 2 →
      ((List.finRange 3).any fun k =>
        (decide (higgsCopyMat4 h k.castSucc 3 ≠ 0 ∧
          higgsCopyMat4 h 3 k.castSucc = -higgsCopyMat4 h k.castSucc 3) &&
         ((List.finRange 4).all fun a => (List.finRange 4).all fun b =>
           decide ((a = k.castSucc ∧ b = 3) ∨ (a = 3 ∧ b = k.castSucc) ∨ higgsCopyMat4 h a b = 0)))) = true) ∧
    (∀ h ∈ higgsNeutral12_TG, pair8 omega6 h = -2 →
      ((List.finRange 4).all fun a => (List.finRange 4).all fun b =>
        decide (higgsCopyMat4 h a b ≠ 0 → a ≠ 3 ∧ b ≠ 3)) = true) := by
  decide +kernel

private lemma higgsCopyMat4_qv5_split_chk :
    (higgsNeutral12_TG.filter fun h => decide (pair8 omega6 h = 2)).length = 6 ∧
    (higgsNeutral12_TG.filter fun h => decide (pair8 omega6 h = -2)).length = 6 ∧
    (∀ h ∈ higgsNeutral12_TG, pair8 omega6 h = 2 ∨ pair8 omega6 h = -2) ∧
    (∀ h ∈ higgsNeutral12_TG, pair8 omega6 h = 2 →
      ∃ k : Fin 3, higgsCopyMat4 h k.castSucc 3 ≠ 0 ∧
        higgsCopyMat4 h 3 k.castSucc = -higgsCopyMat4 h k.castSucc 3 ∧
        ∀ a b : Fin 4, (a = k.castSucc ∧ b = 3) ∨ (a = 3 ∧ b = k.castSucc) ∨ higgsCopyMat4 h a b = 0) ∧
    (∀ h ∈ higgsNeutral12_TG, pair8 omega6 h = -2 →
      ∀ a b : Fin 4, higgsCopyMat4 h a b ≠ 0 → a ≠ 3 ∧ b ≠ 3) := by
  rcases higgsCopyMat4_qv5_split_bool with ⟨hp, hm, hor, hp2, hm2⟩
  refine ⟨hp, hm, hor, ?_, ?_⟩
  · intro h hh hq
    rcases List.any_eq_true.mp (hp2 h hh hq) with ⟨k, _, hk⟩
    rcases Bool.and_eq_true_iff.mp hk with ⟨h1, h2⟩
    rcases of_decide_eq_true h1 with ⟨hnz, hneg⟩
    refine ⟨k, hnz, hneg, fun a b => ?_⟩
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp h2 a (List.mem_finRange a)) b (List.mem_finRange b))
  · intro h hh hq a b
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (hm2 h hh hq) a (List.mem_finRange a)) b (List.mem_finRange b))

private lemma mulVec_single_one_real (M : Matrix (Fin 4) (Fin 4) ℝ) (j i : Fin 4) :
    (M *ᵥ (Pi.single j (1 : ℝ) : Fin 4 → ℝ)) i = M i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma skew4_diag_and_sym (M : Matrix (Fin 4) (Fin 4) ℝ) (hskew : Mᵀ = -M) :
    (∀ i : Fin 4, M i i = 0) ∧ (∀ i j : Fin 4, M j i = -M i j) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have h := congrFun (congrFun hskew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  · have h := congrFun (congrFun hskew i) j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h

/-- Exact Pfaffian determinant identity `M.det = (pfaffian4 M)^2` for any real `4 x 4` skew-symmetric matrix. -/
theorem skew4_det_eq_pfaffian_sq (M : Matrix (Fin 4) (Fin 4) ℝ) (hskew : Mᵀ = -M) :
    M.det = (pfaffian4 M) ^ 2 := by
  rcases skew4_diag_and_sym M hskew with ⟨hd, hs⟩
  rw [det_fin_four]
  simp only [pfaffian4, hd 0, hd 1, hd 2, hd 3,
    hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  ring

private lemma skew4_pf_nullvecs (M : Matrix (Fin 4) (Fin 4) ℝ) (hskew : Mᵀ = -M) :
    M *ᵥ (![0, M 2 3, -M 1 3, M 1 2] : Fin 4 → ℝ) =
      pfaffian4 M • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ∧
    M *ᵥ (![-M 2 3, 0, M 0 3, -M 0 2] : Fin 4 → ℝ) =
      pfaffian4 M • (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ) ∧
    M *ᵥ (![M 1 3, -M 0 3, 0, M 0 1] : Fin 4 → ℝ) =
      pfaffian4 M • (Pi.single 2 (1 : ℝ) : Fin 4 → ℝ) ∧
    M *ᵥ (![-M 1 2, M 0 2, -M 0 1, 0] : Fin 4 → ℝ) =
      pfaffian4 M • (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ) := by
  rcases skew4_diag_and_sym M hskew with ⟨hd, hs⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;>
      simp [pfaffian4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        hd 0, hd 1, hd 2, hd 3, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3,
        Fin.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

private lemma linIndep_pair_of_pivots {u v : Fin 4 → ℝ} (a b : Fin 4)
    (hua : u a = 0) (hub : u b ≠ 0) (hva : v a ≠ 0) (hvb : v b = 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have ha := congrFun hc a
  have hb := congrFun hc b
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
  rw [hua, mul_zero, zero_add] at ha
  rw [hvb, mul_zero, add_zero] at hb
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hb).resolve_right hub
  have hc1 : c 1 = 0 := (mul_eq_zero.mp ha).resolve_right hva
  fin_cases i <;> [exact hc0; exact hc1]

private lemma skew4_ker_finrank_two (M : Matrix (Fin 4) (Fin 4) ℝ) (hskew : Mᵀ = -M)
    (p q a b : Fin 4) (hpq : p ≠ q) (hpa : p ≠ a) (hpb : p ≠ b)
    (hqa : q ≠ a) (hqb : q ≠ b) (hab : a ≠ b)
    (hpq_nz : M p q ≠ 0) (u v : Fin 4 → ℝ) (hu : M *ᵥ u = 0) (hv : M *ᵥ v = 0)
    (hua : u a = 0) (hub : u b ≠ 0) (hva : v a ≠ 0) (hvb : v b = 0) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 2 := by
  rcases skew4_diag_and_sym M hskew with ⟨hd, hs⟩
  have hli : LinearIndependent ℝ ![u, v] := linIndep_pair_of_pivots a b hua hub hva hvb
  have hker : LinearMap.ker M.mulVecLin = Submodule.span ℝ (Set.range ![u, v]) := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      let c0 : ℝ := x b / u b
      let c1 : ℝ := x a / v a
      let y : Fin 4 → ℝ := x - (c0 • u + c1 • v)
      have hya : y a = 0 := by
        dsimp only [y, c0, c1]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hua, mul_zero, zero_add]
        rw [div_mul_cancel₀ _ hva, sub_self]
      have hyb : y b = 0 := by
        dsimp only [y, c0, c1]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvb, mul_zero, add_zero]
        rw [div_mul_cancel₀ _ hub, sub_self]
      have hMy : M *ᵥ y = 0 := by
        dsimp only [y]
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hx, hu, hv, smul_zero, smul_zero, add_zero, sub_zero]
      have huniv : ({p, q, a, b} : Finset (Fin 4)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        simp [Finset.card_insert_of_notMem, hpq, hpa, hpb, hqa, hqb, hab]
      have hsum_pq : ∀ j : Fin 4, (M *ᵥ y) j = M j p * y p + M j q * y q := by
        intro j
        simp only [Matrix.mulVec, dotProduct]
        have hsub : (∑ i : Fin 4, M j i * y i) =
            ∑ i ∈ ({p, q} : Finset (Fin 4)), M j i * y i := by
          refine (Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin 4))) ?_).symm
          intro i _ hi
          have hi_mem : i ∈ ({p, q, a, b} : Finset (Fin 4)) := by
            rw [huniv]; exact Finset.mem_univ i
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi_mem
          rcases hi_mem with rfl | rfl | rfl | rfl
          · exact absurd (Or.inl rfl) hi
          · exact absurd (Or.inr rfl) hi
          · rw [hya, mul_zero]
          · rw [hyb, mul_zero]
        rw [hsub, Finset.sum_pair hpq]
      have hMp : (M *ᵥ y) p = 0 := congrFun hMy p
      have hMq : (M *ᵥ y) q = 0 := congrFun hMy q
      rw [hsum_pq p, hd p, zero_mul, zero_add] at hMp
      rw [hsum_pq q, hd q, zero_mul, add_zero] at hMq
      have hyq : y q = 0 := (mul_eq_zero.mp hMp).resolve_left hpq_nz
      have hqp_nz : M q p ≠ 0 := by
        rw [hs p q]
        exact neg_ne_zero.mpr hpq_nz
      have hyp : y p = 0 := (mul_eq_zero.mp hMq).resolve_left hqp_nz
      have hy0 : y = 0 := by
        ext i
        have hi_mem : i ∈ ({p, q, a, b} : Finset (Fin 4)) := by
          rw [huniv]; exact Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
        rcases hi_mem with rfl | rfl | rfl | rfl <;> assumption
      have hx_eq : x = c0 • u + c1 • v := sub_eq_zero.mp hy0
      rw [hx_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv,
        smul_zero, smul_zero, add_zero]
  rw [hker, finrank_span_eq_card hli, Fintype.card_fin]

private lemma skew4_pf_zero_ne_zero_rank_two (M : Matrix (Fin 4) (Fin 4) ℝ) (hskew : Mᵀ = -M)
    (hpf : pfaffian4 M = 0) (hne : M ≠ 0) :
    Module.finrank ℝ (LinearMap.range M.mulVecLin) = 2 := by
  rcases skew4_diag_and_sym M hskew with ⟨hd, hs⟩
  rcases skew4_pf_nullvecs M hskew with ⟨hn0, hn1, hn2, hn3⟩
  rw [hpf, zero_smul] at hn0 hn1 hn2 hn3
  have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 2 := by
    by_cases h01 : M 0 1 ≠ 0
    · exact skew4_ker_finrank_two M hskew 0 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h01 _ _ hn2 hn3 rfl h01 (neg_ne_zero.mpr h01) rfl
    · by_cases h02 : M 0 2 ≠ 0
      · exact skew4_ker_finrank_two M hskew 0 2 1 3 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) h02 _ _ hn1 hn3 rfl (neg_ne_zero.mpr h02) h02 rfl
      · by_cases h03 : M 0 3 ≠ 0
        · exact skew4_ker_finrank_two M hskew 0 3 1 2 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) h03 _ _ hn1 hn2 rfl h03 (neg_ne_zero.mpr h03) rfl
        · by_cases h12 : M 1 2 ≠ 0
          · exact skew4_ker_finrank_two M hskew 1 2 0 3 (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) h12 _ _ hn0 hn3 rfl h12 (neg_ne_zero.mpr h12) rfl
          · by_cases h13 : M 1 3 ≠ 0
            · exact skew4_ker_finrank_two M hskew 1 3 0 2 (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) h13 _ _ hn0 hn2 rfl (neg_ne_zero.mpr h13) h13 rfl
            · by_cases h23 : M 2 3 ≠ 0
              · exact skew4_ker_finrank_two M hskew 2 3 0 1 (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) h23 _ _ hn0 hn1 rfl h23 (neg_ne_zero.mpr h23) rfl
              · exfalso
                apply hne
                ext i j
                push Not at h01 h02 h03 h12 h13 h23
                fin_cases i <;> fin_cases j <;>
                  simp [hd 0, hd 1, hd 2, hd 3, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3,
                    h01, h02, h03, h12, h13, h23]
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, Module.finrank_fin_fun] at hrk
  omega

/-- Universal `4 x 4` real skew-symmetric decoupling no-go: any `M` with `Mᵀ = -M` has zero
diagonal, cannot equal `diag(0, 0, 0, m4)` with `m4 ≠ 0`, vanishes identically if `copy1..3`
are massless, cannot have rank `1` (`u_i v_j`), and has strictly even rank (`0`, `2`, or `4`). -/
theorem skew4_real_decoupling_nogo (M : Matrix (Fin 4) (Fin 4) ℝ) (hskew : Mᵀ = -M) :
    (∀ i : Fin 4, M i i = 0) ∧
    (∀ m4 : ℝ, m4 ≠ 0 → M ≠ Matrix.diagonal ![0, 0, 0, m4]) ∧
    (M *ᵥ (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) = 0 →
     M *ᵥ (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ) = 0 →
     M *ᵥ (Pi.single 2 (1 : ℝ) : Fin 4 → ℝ) = 0 →
     M = 0 ∧ M *ᵥ (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ) = 0) ∧
    (∀ u v : Fin 4 → ℝ, M = Matrix.of (fun i j => u i * v j) → M = 0) ∧
    M.det = (pfaffian4 M) ^ 2 ∧
    (let r := Module.finrank ℝ (LinearMap.range M.mulVecLin)
     (r = 0 ∨ r = 2 ∨ r = 4) ∧ r ≠ 1 ∧ r ≠ 3) := by
  rcases skew4_diag_and_sym M hskew with ⟨hd, hs⟩
  have hdiag_ne : ∀ m4 : ℝ, m4 ≠ 0 → M ≠ Matrix.diagonal ![0, 0, 0, m4] := by
    intro m4 hm4 heq
    have h33 := congrFun (congrFun heq 3) 3
    rw [Matrix.diagonal_apply, ite_eq_left rfl, hd 3] at h33
    change (0 : ℝ) = m4 at h33
    exact hm4 h33.symm
  have hker3 : M *ᵥ (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) = 0 →
      M *ᵥ (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ) = 0 →
      M *ᵥ (Pi.single 2 (1 : ℝ) : Fin 4 → ℝ) = 0 →
      M = 0 ∧ M *ᵥ (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ) = 0 := by
    intro hc0 hc1 hc2
    have hcol0 : ∀ i : Fin 4, M i 0 = 0 := fun i => by
      have hi := congrFun hc0 i
      rwa [mulVec_single_one_real] at hi
    have hcol1 : ∀ i : Fin 4, M i 1 = 0 := fun i => by
      have hi := congrFun hc1 i
      rwa [mulVec_single_one_real] at hi
    have hcol2 : ∀ i : Fin 4, M i 2 = 0 := fun i => by
      have hi := congrFun hc2 i
      rwa [mulVec_single_one_real] at hi
    have hM0 : M = 0 := by
      ext i j
      fin_cases j
      · exact hcol0 i
      · exact hcol1 i
      · exact hcol2 i
      · fin_cases i
        · change M 0 3 = 0; rw [hs 3 0, hcol0 3, neg_zero]
        · change M 1 3 = 0; rw [hs 3 1, hcol1 3, neg_zero]
        · change M 2 3 = 0; rw [hs 3 2, hcol2 3, neg_zero]
        · exact hd 3
    exact ⟨hM0, by rw [hM0, Matrix.zero_mulVec]⟩
  have hno_rk1 : ∀ u v : Fin 4 → ℝ, M = Matrix.of (fun i j => u i * v j) → M = 0 := by
    intro u v huv
    have huv_diag : ∀ i : Fin 4, u i * v i = 0 := fun i => by
      have hi := congrFun (congrFun huv i) i
      simpa [hd i] using hi.symm
    ext i j
    have hij := congrFun (congrFun huv i) j
    have hji := congrFun (congrFun huv j) i
    simp only [Matrix.of_apply] at hij hji
    have hneg : u j * v i = -(u i * v j) := by
      rw [← hji, ← hij, hs i j]
    have hsq : (u i * v j) ^ 2 = 0 := by
      calc (u i * v j) ^ 2 = -(u i * v j) * (-(u i * v j)) := by ring
        _ = -(u i * v j) * (u j * v i) := by rw [← hneg]
        _ = -((u i * v i) * (u j * v j)) := by ring
        _ = -((0 : ℝ) * 0) := by rw [huv_diag i, huv_diag j]
        _ = 0 := by ring
    rw [hij, sq_eq_zero_iff.mp hsq, Matrix.zero_apply]
  have hdet := skew4_det_eq_pfaffian_sq M hskew
  have hrk : let r := Module.finrank ℝ (LinearMap.range M.mulVecLin)
      (r = 0 ∨ r = 2 ∨ r = 4) ∧ r ≠ 1 ∧ r ≠ 3 := by
    intro r
    have heven : r = 0 ∨ r = 2 ∨ r = 4 := by
      by_cases hpf : pfaffian4 M = 0
      · by_cases hM0 : M = 0
        · left
          dsimp only [r]
          have hrg : LinearMap.range M.mulVecLin = ⊥ := by
            ext y
            simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, hM0, Matrix.zero_mulVec,
              Submodule.mem_bot]
            exact ⟨fun ⟨_, hx⟩ => hx.symm, fun hy => ⟨0, hy.symm⟩⟩
          rw [hrg, finrank_bot]
        · right; left
          exact skew4_pf_zero_ne_zero_rank_two M hskew hpf hM0
      · right; right
        dsimp only [r]
        rcases skew4_pf_nullvecs M hskew with ⟨hn0, hn1, hn2, hn3⟩
        have hsurj : Function.Surjective M.mulVecLin := by
          intro y
          refine ⟨(pfaffian4 M)⁻¹ • (y 0 • ![0, M 2 3, -M 1 3, M 1 2] +
            y 1 • ![-M 2 3, 0, M 0 3, -M 0 2] +
            y 2 • ![M 1 3, -M 0 3, 0, M 0 1] +
            y 3 • ![-M 1 2, M 0 2, -M 0 1, 0]), ?_⟩
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add,
            Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hn0, hn1, hn2, hn3]
          ext i
          fin_cases i <;>
            simp [Fin.ext_iff] <;> field_simp [hpf]
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    refine ⟨heven, ?_, ?_⟩ <;> rcases heven with h | h | h <;> omega
  exact ⟨hd, hdiag_ne, hker3, hno_rk1, hdet, hrk⟩

/-- Every real linear combination of the `12` neutral `(10, 6)` Higgs matrices is strictly skew-symmetric. -/
theorem higgsNeutral12_real_span_skew (c : (Fin 8 → ℤ) → ℝ) :
    let M := (higgsNeutral12_TG.map fun h =>
      c h • (higgsCopyMat4 h).map (Int.cast : ℤ → ℝ)).sum
    Mᵀ = -M := by
  have hsum : ∀ L : List (Matrix (Fin 4) (Fin 4) ℝ),
      (∀ A ∈ L, Aᵀ = -A) → L.sumᵀ = -L.sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons A As ih =>
      simp only [List.sum_cons, Matrix.transpose_add]
      rw [hL A (by simp), ih (fun B hB => hL B (by simp [hB]))]
      abel
  apply hsum
  intro A hA
  rcases List.mem_map.mp hA with ⟨h, hh, rfl⟩
  have hskZ := (higgsCopyMat4_skew_chk h hh).1
  have hskR : ((higgsCopyMat4 h).map (Int.cast : ℤ → ℝ))ᵀ =
      -((higgsCopyMat4 h).map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have hij := congrFun (congrFun hskZ i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply] at hij ⊢
    exact_mod_cast hij
  rw [Matrix.transpose_smul, hskR, smul_neg]

private lemma copyList4_mod4_chk : ∀ r ∈ copyList4, r 5 % 4 = 1 := by decide +kernel
private lemma higgs24_TG_mod4_chk : ∀ h ∈ higgs24_TG, h 5 % 4 = 2 := by decide +kernel
private lemma a3Roots12_mod4_chk : ∀ a ∈ a3Roots12, a 5 % 4 = 0 := by decide +kernel

/-- Exact vanishing of `E_8` cross-channels (`16_i x 16bar_j` via `higgs24_TG` and `16_i x 16_j` via `a3Roots12`)
by the `Z_4` grading `r 5 % 4`. -/
theorem E8_cross_channels_vanish :
    (∀ r1 ∈ copyList4, ∀ r2 ∈ copyList4, ∀ h ∈ higgs24_TG, r1 + (-r2) + h ≠ 0) ∧
    (∀ r1 ∈ copyList4, ∀ r2 ∈ copyList4, ∀ a ∈ a3Roots12, r1 + r2 + a ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro r1 hr1 r2 hr2 h hh heq
    have h5 := congrFun heq 5
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h5
    have h1 := copyList4_mod4_chk r1 hr1
    have h2 := copyList4_mod4_chk r2 hr2
    have h3 := higgs24_TG_mod4_chk h hh
    omega
  · intro r1 hr1 r2 hr2 a ha heq
    have h5 := congrFun heq 5
    simp only [Pi.add_apply, Pi.zero_apply] at h5
    have h1 := copyList4_mod4_chk r1 hr1
    have h2 := copyList4_mod4_chk r2 hr2
    have h3 := a3Roots12_mod4_chk a ha
    omega

/-- Off-diagonal `4 x 4` coupling matrix of `a ∈ a3Roots12` on `copyAt i x (-copyAt j)` evaluated on
the canonical `nu^c` state (`isSpecies 1`) with `epsTits r1 (-r2)`. -/
def a3CopyMat4 (a : Fin 8 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    ((copyAt i).filter (isSpecies 1)).foldl (fun acc r1 =>
      ((copyAt j).filter (isSpecies 1)).foldl (fun acc2 r2 =>
        if r1 - r2 + a = 0 then acc2 + epsTits r1 (-r2) else acc2) acc) 0

/-- Diagonal `4 x 4` Cartan action matrix on `copyAt 0..3` induced by `pair8 v`. -/
def cartanCopyMat4 (v : Fin 8 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal fun i => pair8 v ((copyAt i).headD 0)

def Q_v5_mat4 : Matrix (Fin 4) (Fin 4) ℤ := cartanCopyMat4 omega6
def Q_fam1_mat4 : Matrix (Fin 4) (Fin 4) ℤ := cartanCopyMat4 (Roof.node 6)
def Q_fam2_mat4 : Matrix (Fin 4) (Fin 4) ℤ := cartanCopyMat4 (Roof.node 6 + (2 : ℤ) • Roof.node 7)

def a3Cartan3 : List (Matrix (Fin 4) (Fin 4) ℤ) :=
  [Q_v5_mat4, Q_fam1_mat4, Q_fam2_mat4]

/-- All `15` generators of the `(1, 15)` `A_3^{fam}` adjoint representation acting on `copyAt i x (-copyAt j)`:
`12` single-entry off-diagonal shift matrices `a3CopyMat4 a` plus the `3` traceless Cartans. -/
def a3Adj15 : List (Matrix (Fin 4) (Fin 4) ℤ) :=
  (a3Roots12.map a3CopyMat4) ++ a3Cartan3

private lemma a3CopyMat4_bool :
    a3Roots12.length = 12 ∧
    (∀ a ∈ a3Roots12,
      (∑ i : Fin 4, a3CopyMat4 a i i) = 0 ∧
      (∀ i : Fin 4, a3CopyMat4 a i i = 0) ∧
      ((List.finRange 4).flatMap fun i =>
        (List.finRange 4).filter fun j => decide (a3CopyMat4 a i j ≠ 0)).length = 1 ∧
      ((List.finRange 4).any fun i => (List.finRange 4).any fun j =>
        (decide (i ≠ j ∧ (a3CopyMat4 a i j = 1 ∨ a3CopyMat4 a i j = -1)) &&
         ((List.finRange 4).all fun p => (List.finRange 4).all fun q =>
           decide ((p ≠ i ∨ q ≠ j) → a3CopyMat4 a p q = 0)))) = true) ∧
    (a3Roots12.filter fun a => decide (pair8 omega6 a = 4)).length = 3 ∧
    (a3Roots12.filter fun a => decide (pair8 omega6 a = -4)).length = 3 ∧
    (a3Roots12.filter fun a => decide (pair8 omega6 a = 0)).length = 6 ∧
    (∀ a ∈ a3Roots12, pair8 omega6 a = 4 →
      ((List.finRange 3).any fun k =>
        (decide (a3CopyMat4 a 3 k.castSucc ≠ 0) &&
         ((List.finRange 4).all fun p => (List.finRange 4).all fun q =>
           decide ((p ≠ 3 ∨ q ≠ k.castSucc) → a3CopyMat4 a p q = 0)))) = true) ∧
    (∀ a ∈ a3Roots12, ∀ k : Fin 3, a3CopyMat4 a 3 k.castSucc ≠ 0 → pair8 omega6 a = 4) := by
  decide +kernel

private lemma a3CopyMat4_chk :
    a3Roots12.length = 12 ∧
    (∀ a ∈ a3Roots12,
      Matrix.trace (a3CopyMat4 a) = 0 ∧
      (∀ i : Fin 4, a3CopyMat4 a i i = 0) ∧
      ((List.finRange 4).flatMap fun i =>
        (List.finRange 4).filter fun j => decide (a3CopyMat4 a i j ≠ 0)).length = 1 ∧
      (∃ i j : Fin 4, i ≠ j ∧ (a3CopyMat4 a i j = 1 ∨ a3CopyMat4 a i j = -1) ∧
        ∀ p q : Fin 4, (p ≠ i ∨ q ≠ j) → a3CopyMat4 a p q = 0)) ∧
    (a3Roots12.filter fun a => decide (pair8 omega6 a = 4)).length = 3 ∧
    (a3Roots12.filter fun a => decide (pair8 omega6 a = -4)).length = 3 ∧
    (a3Roots12.filter fun a => decide (pair8 omega6 a = 0)).length = 6 ∧
    (∀ a ∈ a3Roots12, pair8 omega6 a = 4 ↔
      ∃ k : Fin 3, a3CopyMat4 a 3 k.castSucc ≠ 0 ∧
        ∀ p q : Fin 4, (p ≠ 3 ∨ q ≠ k.castSucc) → a3CopyMat4 a p q = 0) := by
  rcases a3CopyMat4_bool with ⟨hlen, hprops, h4p, h4m, h0, hfwd, hbwd⟩
  refine ⟨hlen, ?_, h4p, h4m, h0, ?_⟩
  · intro a ha
    rcases hprops a ha with ⟨htr, hd, hcnt, hex⟩
    refine ⟨htr, hd, hcnt, ?_⟩
    rcases List.any_eq_true.mp hex with ⟨i, _, hi⟩
    rcases List.any_eq_true.mp hi with ⟨j, _, hij⟩
    rcases Bool.and_eq_true_iff.mp hij with ⟨h1, h2⟩
    rcases of_decide_eq_true h1 with ⟨hij_ne, hsgn⟩
    refine ⟨i, j, hij_ne, hsgn, fun p q => ?_⟩
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp h2 p (List.mem_finRange p)) q (List.mem_finRange q))
  · intro a ha
    constructor
    · intro hq
      rcases List.any_eq_true.mp (hfwd a ha hq) with ⟨k, _, hk⟩
      rcases Bool.and_eq_true_iff.mp hk with ⟨h1, h2⟩
      refine ⟨k, of_decide_eq_true h1, fun p q => ?_⟩
      exact of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp h2 p (List.mem_finRange p)) q (List.mem_finRange q))
    · rintro ⟨k, hknz, _⟩
      exact hbwd a ha k hknz

private lemma a3Cartan3_chk :
    Q_v5_mat4 = Matrix.diagonal ![1, 1, 1, -3] ∧
    Q_fam1_mat4 = Matrix.diagonal ![-1, 1, 0, 0] ∧
    Q_fam2_mat4 = Matrix.diagonal ![-1, -1, 2, 0] ∧
    (∀ i : Fin 4, ∀ r ∈ copyAt i,
      pair8 omega6 r = Q_v5_mat4 i i ∧
      pair8 (Roof.node 6) r = Q_fam1_mat4 i i ∧
      pair8 (Roof.node 6 + (2 : ℤ) • Roof.node 7) r = Q_fam2_mat4 i i) ∧
    a3Adj15.length = 15 ∧
    (∀ A ∈ a3Adj15, Matrix.trace A = 0) := by
  decide +kernel

private lemma single_entry_mat_rank_one (A : Matrix (Fin 4) (Fin 4) ℝ)
    (i j : Fin 4) (hnz : A i j ≠ 0) (hzero : ∀ p q : Fin 4, (p ≠ i ∨ q ≠ j) → A p q = 0) :
    Module.finrank ℝ (LinearMap.range A.mulVecLin) = 1 := by
  have hAx : ∀ x : Fin 4 → ℝ, A *ᵥ x = (A i j * x j) • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
    intro x
    ext p
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hp : p = i
    · subst hp
      rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single j
        (fun b _ hbj => by rw [hzero p b (Or.inr hbj), zero_mul])
        (fun hj => (hj (Finset.mem_univ j)).elim)]
    · rw [ite_eq_right hp, mul_zero]
      exact Finset.sum_eq_zero fun q _ => by rw [hzero p q (Or.inl hp), zero_mul]
  have hrange : LinearMap.range A.mulVecLin =
      Submodule.span ℝ {(Pi.single i (1 : ℝ) : Fin 4 → ℝ)} := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨A i j * x j, (hAx x).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨(c / A i j) • (Pi.single j (1 : ℝ) : Fin 4 → ℝ), ?_⟩
      rw [Matrix.mulVecLin_apply, hAx]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      rw [mul_comm (A i j), div_mul_cancel₀ c hnz]
  have hne : (Pi.single i (1 : ℝ) : Fin 4 → ℝ) ≠ 0 := by
    intro h0
    have hi := congrFun h0 i
    simp [Pi.single_eq_same] at hi
  rw [hrange, finrank_span_singleton hne]

/-- Universal `su(4)` tracelessness no-go over `ℝ`: every traceless `4 x 4` real matrix `M` fails
to isolate `copy4` diagonally (`M = diag(0, 0, 0, m4)` implies `m4 = 0`, and `diag(d0, d1, d2, d3)`
with `d0, d1, d2 > 0` forces `d3 < 0`). -/
theorem traceless4_diagonal_decoupling_nogo (M : Matrix (Fin 4) (Fin 4) ℝ)
    (htr : Matrix.trace M = 0) :
    (∀ m4 : ℝ, M = Matrix.diagonal ![0, 0, 0, m4] → m4 = 0 ∧ M = 0) ∧
    (∀ d : Fin 4 → ℝ, M = Matrix.diagonal d → (∀ i : Fin 3, 0 < d i.castSucc) → d 3 < 0) := by
  have hsum : M 0 0 + M 1 1 + M 2 2 + M 3 3 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using htr
  constructor
  · intro m4 hm4
    have h00 : M 0 0 = 0 := by
      rw [hm4]
      simp [Matrix.cons_val_zero]
    have h11 : M 1 1 = 0 := by
      rw [hm4]
      simp [Matrix.cons_val_one]
    have h22 : M 2 2 = 0 := by
      rw [hm4]
      simp [Matrix.cons_val_two]
    have h33 : M 3 3 = m4 := by
      rw [hm4]
      simp [Matrix.cons_val_three]
    have hm0 : m4 = 0 := by linarith
    refine ⟨hm0, ?_⟩
    rw [hm4, hm0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
  · intro d hd hpos
    have h00 : M 0 0 = d 0 := by rw [hd]; simp
    have h11 : M 1 1 = d 1 := by rw [hd]; simp
    have h22 : M 2 2 = d 2 := by rw [hd]; simp
    have h33 : M 3 3 = d 3 := by rw [hd]; simp
    have hd0 := hpos 0
    have hd1 := hpos 1
    have hd2 := hpos 2
    change 0 < d 0 at hd0
    change 0 < d 1 at hd1
    change 0 < d 2 at hd2
    linarith

/-- Every real linear combination of the `15` `(1, 15)` `A_3^{fam}` matrices has zero trace. -/
theorem a3Adj15_real_span_traceless (c : Matrix (Fin 4) (Fin 4) ℤ → ℝ) :
    Matrix.trace ((a3Adj15.map fun A => c A • A.map (Int.cast : ℤ → ℝ)).sum) = 0 := by
  have hsum : ∀ L : List (Matrix (Fin 4) (Fin 4) ℝ),
      (∀ B ∈ L, Matrix.trace B = 0) → Matrix.trace L.sum = 0 := by
    intro L hL
    induction L with
    | nil => simp [Matrix.trace_zero]
    | cons B Bs ih =>
      simp only [List.sum_cons, Matrix.trace_add]
      rw [hL B (by simp), ih (fun C hC => hL C (by simp [hC])), add_zero]
  apply hsum
  intro B hB
  rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
  rw [Matrix.trace_smul, smul_eq_mul]
  have hcast : Matrix.trace (A.map (Int.cast : ℤ → ℝ)) = ((Matrix.trace A : ℤ) : ℝ) := by
    simp [Matrix.trace, Matrix.diag]
  rw [hcast, a3Cartan3_chk.2.2.2.2.2 A hA, Int.cast_zero, mul_zero]

/-- Unique SM-singlet `nu_R^c` root (`isSpecies 1`) in `EdgeAxes.copy4`. -/
def r_nu4 : Fin 8 → ℤ := ![-2, -3, -4, -6, -5, -3, -2, -1]

/-- Embed an `E_8` vector into `E_{10}` (`0` on nodes `9, 10`). -/
def embed10 (r : Fin 8 → ℤ) : Fin 10 → ℤ :=
  fun i => if h : i.val < 8 then r ⟨i.val, h⟩ else 0

/-- `E_{10}` real root lift of `2 * r_nu4` at `(L, f) = (1, 3)` (`nrmE 10 = 2`; `(4, 4)` slot of
`Sym^2(4)` in motivational `D_5 x A_4` physics context, where `Sym^2(4)` itself is not constructed in §2). -/
def v_nu4_13 : Fin 10 → ℤ := ![4, 6, 8, 12, 10, 10, 8, 6, 4, 1]

/-- `E_{10}` real root lift of `2 * r_nu4` at `(L, f) = (3, 1)` (`nrmE 10 = 2`, `sE 10 9 v_nu4_13`). -/
def v_nu4_31 : Fin 10 → ℤ := ![4, 6, 8, 12, 10, 10, 8, 6, 4, 3]

/-- `E_{10}` null lift of `2 * r_nu4` at `(L, f) = (2, 2)` (`nrmE 10 = 0`, `A_4` labels `![0, 0, 0, 0]`). -/
def v_nu4_22 : Fin 10 → ℤ := ![4, 6, 8, 12, 10, 10, 8, 6, 4, 2]

private lemma r_nu4_chk :
    r_nu4 ∈ EdgeAxes.copy4 ∧
    isSpecies 1 r_nu4 = true ∧
    EdgeAxes.c1 r_nu4 = 0 ∧ EdgeAxes.c2 r_nu4 = 0 ∧
    EdgeAxes.twoT3 r_nu4 = 0 ∧ EdgeAxes.sixY r_nu4 = 0 ∧
    (∀ r ∈ EdgeAxes.copy4,
      (EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ EdgeAxes.twoT3 r = 0 ∧ EdgeAxes.sixY r = 0) ↔
        r = r_nu4) ∧
    (∀ r ∈ EdgeAxes.copy4, isSpecies 1 r = true ↔ r = r_nu4) ∧
    (EdgeAxes.copy4.filter fun r => decide (r ≠ r_nu4)).length = 15 ∧
    (2 : ℤ) • r_nu4 ∉ e8Roots ∧
    -((2 : ℤ) • r_nu4) ∉ e8Roots := by
  decide +kernel

private lemma e10_nu4_lifts_chk :
    v_nu4_13 = embed10 ((2 : ℤ) • r_nu4) + (4 : ℤ) • delta10Vec + eVec 10 9 ∧
    v_nu4_31 = embed10 ((2 : ℤ) • r_nu4) + (4 : ℤ) • delta10Vec + (3 : ℤ) • eVec 10 9 ∧
    v_nu4_22 = embed10 ((2 : ℤ) • r_nu4) + (4 : ℤ) • delta10Vec + (2 : ℤ) • eVec 10 9 ∧
    v_nu4_31 = sE 10 9 v_nu4_13 ∧
    (v_nu4_13 9 = 1 ∧ v_nu4_13 8 - v_nu4_13 9 = 3 ∧ v_nu4_13 5 = 10) ∧
    (v_nu4_31 9 = 3 ∧ v_nu4_31 8 - v_nu4_31 9 = 1 ∧ v_nu4_31 5 = 10) ∧
    (v_nu4_22 9 = 2 ∧ v_nu4_22 8 - v_nu4_22 9 = 2 ∧ v_nu4_22 5 = 10) ∧
    nrmE 10 v_nu4_13 = 2 ∧ nrmE 10 v_nu4_31 = 2 ∧ nrmE 10 v_nu4_22 = 0 ∧
    d5Labels10 v_nu4_13 = ![0, 0, 0, 0, -2] ∧
    d5Labels10 (-v_nu4_13) = ![0, 0, 0, 0, 2] ∧
    a4Labels10 v_nu4_13 = ![0, 0, 1, -2] ∧
    d5Labels10 v_nu4_31 = ![0, 0, 0, 0, -2] ∧
    a4Labels10 v_nu4_31 = ![0, 0, -1, 2] ∧
    d5Labels10 v_nu4_22 = ![0, 0, 0, 0, -2] ∧
    a4Labels10 v_nu4_22 = ![0, 0, 0, 0] ∧
    ([4, 3, 1, 2, 0, 3, 2, 4, 3, 1] : List (Fin 5)).foldl
      (fun w k => d5WeightRefl k w) (d5Labels10 v_nu4_13) = ![0, 2, 0, 0, 0] := by
  decide +kernel

private lemma v_nu4_13_to_126_chk :
    ([9, 8, 7, 6, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1] : List (Fin 10)).foldl
      (fun u k => sE 10 k u) v_nu4_13 = v_l10_126 := by
  decide +kernel

private lemma isRoot_cartanE10_of_sE_fold :
    ∀ (steps : List (Fin 10)) (v w : Fin 10 → ℤ),
      steps.foldl (fun u k => sE 10 k u) v = w →
      IsRoot (cartanE 10) w → IsRoot (cartanE 10) v
  | [], v, w, h, hw => by simp only [List.foldl_nil] at h; rwa [h]
  | k :: ks, v, w, h, hw => by
      simp only [List.foldl_cons] at h
      have ih := isRoot_cartanE10_of_sE_fold ks (sE 10 k v) w h hw
      have hrefl := IsRoot.refl (M := cartanE 10) k ih
      rwa [← sE_eq_refl 10 k (sE 10 k v), sE_invol 10 k v] at hrefl

/-- Exact `4 x 4` identity matrix `I_4` + `Q_{v5}` algebraic projection over `ℚ` and `ℝ`:
`(1/4)(1 - Q_{v5}) = diag(0, 0, 0, 1)` (`trace = 1`), where `1` is the literal `4 x 4` identity
matrix `I_4` (motivated by an external `U(1)` / `A_4` singlet trace degree of freedom outside
`su(4)`, NOT derived in Lean from an `E_{10}` `embed10` Cartan element since `∑ copyAt i = 0` in `ℤ^8`). -/
theorem E10_A4_singlet_Qv5_identity :
    (1 / 4 : ℚ) • ((1 : Matrix (Fin 4) (Fin 4) ℚ) - Matrix.diagonal ![1, 1, 1, -3]) =
      Matrix.diagonal ![0, 0, 0, 1] ∧
    (1 / 4 : ℚ) • ((1 : Matrix (Fin 4) (Fin 4) ℚ) - Q_v5_mat4.map (Int.cast : ℤ → ℚ)) =
      Matrix.diagonal ![0, 0, 0, 1] ∧
    (1 / 4 : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℝ) - Matrix.diagonal ![1, 1, 1, -3]) =
      Matrix.diagonal ![0, 0, 0, 1] ∧
    Matrix.trace (Matrix.diagonal ![0, 0, 0, (1 : ℝ)]) = 1 := by
  have hQ : (1 / 4 : ℚ) • ((1 : Matrix (Fin 4) (Fin 4) ℚ) - Matrix.diagonal ![1, 1, 1, -3]) =
      Matrix.diagonal ![0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; try norm_num)
  have hQv5 : (1 / 4 : ℚ) • ((1 : Matrix (Fin 4) (Fin 4) ℚ) - Q_v5_mat4.map (Int.cast : ℤ → ℚ)) =
      Matrix.diagonal ![0, 0, 0, 1] := by
    have hmat : Q_v5_mat4.map (Int.cast : ℤ → ℚ) = Matrix.diagonal ![1, 1, 1, -3] := by
      rw [a3Cartan3_chk.1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
    rw [hmat, hQ]
  have hR : (1 / 4 : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℝ) - Matrix.diagonal ![1, 1, 1, -3]) =
      Matrix.diagonal ![0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; try norm_num)
  have htr : Matrix.trace (Matrix.diagonal ![0, 0, 0, (1 : ℝ)]) = 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
  exact ⟨hQ, hQv5, hR, htr⟩

/-- **Headline Theorem 2 (`E8_Copy4_Decoupling_NoGo_And_E10_Escape`, `D-P2`, `shape, not a result`):**
1. Exact `E_8` Higgs neutral mediator census (`ewDoublet40_TG.length = 40`, `higgs24_TG.length = 24`,
   `higgsNeutralU6_TG.length = 6`, `higgsNeutralD6_TG.length = 6`, `higgsNeutral12_TG.length = 12`,
   matching `hNeutralU` / `hNeutralD`), lepton-quark agreement of `higgsCopyMat4` across
   `higgsNeutral12_TG`, strict skew-symmetry (`Mᵀ = -M`, zero diagonal, `2` nonzero entries,
   `finrank range = 2`), and exact `6 + 6` `pair8 omega6` split (`+2` pairing `(k, 3)/(3, k)` for
   `k : Fin 3`, `-2` pairing solely within `{0, 1, 2}`).
2. Universal `4 x 4` real skew-symmetric decoupling no-go (applying to every real linear combination
   of `higgsCopyMat4` over `higgsNeutral12_TG`): zero diagonal, `M ≠ diag(0, 0, 0, m4)` for `m4 ≠ 0`,
   vanishing on `{e_0, e_1, e_2}` forces `M = 0` (`e_3` massless too), zero rank-`1` outer products,
   `M.det = (pfaffian4 M)^2`, and strictly even rank (`0`, `2`, or `4`; never `1` or `3`).
3. Exact vanishing of `E_8` cross-channels (`16_i x 16bar_j` via `higgs24_TG` and `16_i x 16_j` via `a3Roots12`).
4. Full `15`-element `A_3^{fam}` family basis `a3Adj15` (`12` single-entry off-diagonal `a3CopyMat4`
   matrices evaluated on the canonical `isSpecies 1` (`nu^c`) representative of each copy, of rank `1`
   with `3 + 3 + 6` `pair8 omega6` split, plus `3` traceless `pair8`-induced Cartans `Q_v5_mat4`,
   `Q_fam1_mat4`, `Q_fam2_mat4`, all `15` having `trace = 0`, without claiming linear independence or
   Lie-bracket closure in the theorem type), every real linear combination in `a3Adj15` having
   `trace = 0`, and universal `su(4)` tracelessness no-go over `ℝ`.
5. Exact `E_{10}` witnesses and `4 x 4` identity-plus-`Q_{v5}` projection: unique SM-singlet `r_nu4`
   (`isSpecies 1`) in `EdgeAxes.copy4` (leaving `15` SM-charged states and satisfying
   `(2 : ℤ) • r_nu4 ∉ e8Roots ∧ -((2 : ℤ) • r_nu4) ∉ e8Roots`), real `E_{10}` roots `v_nu4_13` at
   `(1, 3)` and `v_nu4_31` at `(3, 1)` (`nrmE 10 = 2`, `IsRoot (cartanE 10)`,
   `d5Labels10 = ![0, 0, 0, 0, -2]` conjugate to `126`), null `v_nu4_22` at `(2, 2)` (`nrmE 10 = 0`,
   `a4Labels10 = ![0, 0, 0, 0]`), and the algebraic `(1/4)(1 - Q_{v5}) = diag(0, 0, 0, 1)` projection
   over `ℚ` and `ℝ` (`trace = 1`), where `1` is the literal `4 x 4` identity matrix `I_4` (motivated by
   an external `U(1)` / `A_4` singlet trace degree of freedom outside `su(4)`, NOT derived in Lean from
   an `E_{10}` `embed10` Cartan element since `∑ copyAt i = 0` in `ℤ^8`). -/
theorem E8_Copy4_Decoupling_NoGo_And_E10_Escape :
    (ewDoublet40_TG.length = 40 ∧ higgs24_TG.length = 24 ∧
      higgsNeutralU6_TG.length = 6 ∧ higgsNeutralD6_TG.length = 6 ∧
      higgsNeutral12_TG.length = 12 ∧
      higgsNeutralU6_TG = hNeutralU ∧ higgsNeutralD6_TG = hNeutralD ∧
      (∀ h ∈ higgsNeutralU6_TG, yukawa4 h 0 1 = yukawa4 h 4 5 ∧ yukawa4 h 2 3 = 0 ∧ yukawa4 h 6 7 = 0) ∧
      (∀ h ∈ higgsNeutralD6_TG, yukawa4 h 2 3 = yukawa4 h 6 7 ∧ yukawa4 h 0 1 = 0 ∧ yukawa4 h 4 5 = 0) ∧
      (∀ h ∈ higgsNeutral12_TG,
        (higgsCopyMat4 h)ᵀ = -higgsCopyMat4 h ∧
        (∀ i : Fin 4, higgsCopyMat4 h i i = 0) ∧
        ((List.finRange 4).flatMap fun i =>
          (List.finRange 4).filter fun j => decide (higgsCopyMat4 h i j ≠ 0)).length = 2 ∧
        Module.finrank ℝ (LinearMap.range ((higgsCopyMat4 h).map (Int.cast : ℤ → ℝ)).mulVecLin) = 2) ∧
      ((higgsNeutral12_TG.filter fun h => decide (pair8 omega6 h = 2)).length = 6 ∧
       (higgsNeutral12_TG.filter fun h => decide (pair8 omega6 h = -2)).length = 6 ∧
       (∀ h ∈ higgsNeutral12_TG, pair8 omega6 h = 2 →
         ∃ k : Fin 3, higgsCopyMat4 h k.castSucc 3 ≠ 0 ∧
           higgsCopyMat4 h 3 k.castSucc = -higgsCopyMat4 h k.castSucc 3 ∧
           ∀ a b : Fin 4, (a = k.castSucc ∧ b = 3) ∨ (a = 3 ∧ b = k.castSucc) ∨ higgsCopyMat4 h a b = 0) ∧
       (∀ h ∈ higgsNeutral12_TG, pair8 omega6 h = -2 →
         ∀ a b : Fin 4, higgsCopyMat4 h a b ≠ 0 → a ≠ 3 ∧ b ≠ 3))) ∧
    ((∀ c : (Fin 8 → ℤ) → ℝ,
        let M := (higgsNeutral12_TG.map fun h =>
          c h • (higgsCopyMat4 h).map (Int.cast : ℤ → ℝ)).sum
        Mᵀ = -M) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ = -M →
        (∀ i : Fin 4, M i i = 0) ∧
        (∀ m4 : ℝ, m4 ≠ 0 → M ≠ Matrix.diagonal ![0, 0, 0, m4]) ∧
        (M *ᵥ (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) = 0 →
         M *ᵥ (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ) = 0 →
         M *ᵥ (Pi.single 2 (1 : ℝ) : Fin 4 → ℝ) = 0 →
         M = 0 ∧ M *ᵥ (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ) = 0) ∧
        (∀ u v : Fin 4 → ℝ, M = Matrix.of (fun i j => u i * v j) → M = 0) ∧
        M.det = (pfaffian4 M) ^ 2 ∧
        (let r := Module.finrank ℝ (LinearMap.range M.mulVecLin)
         (r = 0 ∨ r = 2 ∨ r = 4) ∧ r ≠ 1 ∧ r ≠ 3))) ∧
    ((∀ r1 ∈ copyList4, ∀ r2 ∈ copyList4, ∀ h ∈ higgs24_TG, r1 + (-r2) + h ≠ 0) ∧
      (∀ r1 ∈ copyList4, ∀ r2 ∈ copyList4, ∀ a ∈ a3Roots12, r1 + r2 + a ≠ 0)) ∧
    ((a3Roots12.length = 12 ∧ a3Adj15.length = 15 ∧
      (∀ a ∈ a3Roots12,
        Matrix.trace (a3CopyMat4 a) = 0 ∧
        (∀ i : Fin 4, a3CopyMat4 a i i = 0) ∧
        ((List.finRange 4).flatMap fun i =>
          (List.finRange 4).filter fun j => decide (a3CopyMat4 a i j ≠ 0)).length = 1 ∧
        Module.finrank ℝ (LinearMap.range ((a3CopyMat4 a).map (Int.cast : ℤ → ℝ)).mulVecLin) = 1) ∧
      ((a3Roots12.filter fun a => decide (pair8 omega6 a = 4)).length = 3 ∧
       (a3Roots12.filter fun a => decide (pair8 omega6 a = -4)).length = 3 ∧
       (a3Roots12.filter fun a => decide (pair8 omega6 a = 0)).length = 6 ∧
       (∀ a ∈ a3Roots12, pair8 omega6 a = 4 ↔
         ∃ k : Fin 3, a3CopyMat4 a 3 k.castSucc ≠ 0 ∧
           ∀ p q : Fin 4, (p ≠ 3 ∨ q ≠ k.castSucc) → a3CopyMat4 a p q = 0))) ∧
      (Q_v5_mat4 = Matrix.diagonal ![1, 1, 1, -3] ∧
       Q_fam1_mat4 = Matrix.diagonal ![-1, 1, 0, 0] ∧
       Q_fam2_mat4 = Matrix.diagonal ![-1, -1, 2, 0] ∧
       (∀ i : Fin 4, ∀ r ∈ copyAt i,
         pair8 omega6 r = Q_v5_mat4 i i ∧
         pair8 (Roof.node 6) r = Q_fam1_mat4 i i ∧
         pair8 (Roof.node 6 + (2 : ℤ) • Roof.node 7) r = Q_fam2_mat4 i i) ∧
       ∀ A ∈ a3Adj15, Matrix.trace A = 0) ∧
      (∀ c : Matrix (Fin 4) (Fin 4) ℤ → ℝ,
        Matrix.trace ((a3Adj15.map fun A => c A • A.map (Int.cast : ℤ → ℝ)).sum) = 0) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Matrix.trace M = 0 →
        (∀ m4 : ℝ, M = Matrix.diagonal ![0, 0, 0, m4] → m4 = 0 ∧ M = 0) ∧
        (∀ d : Fin 4 → ℝ, M = Matrix.diagonal d → (∀ i : Fin 3, 0 < d i.castSucc) → d 3 < 0))) ∧
    ((r_nu4 ∈ EdgeAxes.copy4 ∧ isSpecies 1 r_nu4 = true ∧
      EdgeAxes.c1 r_nu4 = 0 ∧ EdgeAxes.c2 r_nu4 = 0 ∧
      EdgeAxes.twoT3 r_nu4 = 0 ∧ EdgeAxes.sixY r_nu4 = 0 ∧
      qT3L r_nu4 = 0 ∧ qY r_nu4 = 0 ∧
      (∀ r ∈ EdgeAxes.copy4,
        (EdgeAxes.c1 r = 0 ∧ EdgeAxes.c2 r = 0 ∧ EdgeAxes.twoT3 r = 0 ∧ EdgeAxes.sixY r = 0) ↔
          r = r_nu4) ∧
      (EdgeAxes.copy4.filter fun r => decide (r ≠ r_nu4)).length = 15 ∧
      (2 : ℤ) • r_nu4 ∉ e8Roots ∧ -((2 : ℤ) • r_nu4) ∉ e8Roots) ∧
      (v_nu4_13 = embed10 ((2 : ℤ) • r_nu4) + (4 : ℤ) • delta10Vec + eVec 10 9 ∧
       v_nu4_13 9 = 1 ∧ v_nu4_13 8 - v_nu4_13 9 = 3 ∧ v_nu4_13 5 = 10 ∧
       nrmE 10 v_nu4_13 = 2 ∧ IsRoot (cartanE 10) v_nu4_13 ∧
       d5Labels10 v_nu4_13 = ![0, 0, 0, 0, -2] ∧
       d5Labels10 (-v_nu4_13) = ![0, 0, 0, 0, 2] ∧
       a4Labels10 v_nu4_13 = ![0, 0, 1, -2] ∧
       ([4, 3, 1, 2, 0, 3, 2, 4, 3, 1] : List (Fin 5)).foldl
         (fun w k => d5WeightRefl k w) (d5Labels10 v_nu4_13) = ![0, 2, 0, 0, 0]) ∧
      (v_nu4_31 = embed10 ((2 : ℤ) • r_nu4) + (4 : ℤ) • delta10Vec + (3 : ℤ) • eVec 10 9 ∧
       v_nu4_31 = sE 10 9 v_nu4_13 ∧
       v_nu4_31 9 = 3 ∧ v_nu4_31 8 - v_nu4_31 9 = 1 ∧
       nrmE 10 v_nu4_31 = 2 ∧ IsRoot (cartanE 10) v_nu4_31 ∧
       d5Labels10 v_nu4_31 = ![0, 0, 0, 0, -2] ∧ a4Labels10 v_nu4_31 = ![0, 0, -1, 2]) ∧
      (v_nu4_22 = embed10 ((2 : ℤ) • r_nu4) + (4 : ℤ) • delta10Vec + (2 : ℤ) • eVec 10 9 ∧
       v_nu4_22 9 = 2 ∧ v_nu4_22 8 - v_nu4_22 9 = 2 ∧
       nrmE 10 v_nu4_22 = 0 ∧
       d5Labels10 v_nu4_22 = ![0, 0, 0, 0, -2] ∧ a4Labels10 v_nu4_22 = ![0, 0, 0, 0]) ∧
      ((1 / 4 : ℚ) • ((1 : Matrix (Fin 4) (Fin 4) ℚ) - Matrix.diagonal ![1, 1, 1, -3]) =
         Matrix.diagonal ![0, 0, 0, 1] ∧
       (1 / 4 : ℚ) • ((1 : Matrix (Fin 4) (Fin 4) ℚ) - Q_v5_mat4.map (Int.cast : ℤ → ℚ)) =
         Matrix.diagonal ![0, 0, 0, 1] ∧
       (1 / 4 : ℝ) • ((1 : Matrix (Fin 4) (Fin 4) ℝ) - Matrix.diagonal ![1, 1, 1, -3]) =
         Matrix.diagonal ![0, 0, 0, 1] ∧
       Matrix.trace (Matrix.diagonal ![0, 0, 0, (1 : ℝ)]) = 1)) := by
  rcases higgs_tg_census_chk with ⟨h40, h24, hu6, hd6, h12, hu_eq, hd_eq⟩
  rcases higgsCopyMat4_quark_eq_chk with ⟨hq_u, hq_d⟩
  rcases higgsCopyMat4_qv5_split_chk with ⟨hp2, hm2, _, hp2_k, hm2_k⟩
  have hh_rk : ∀ h ∈ higgsNeutral12_TG,
      (higgsCopyMat4 h)ᵀ = -higgsCopyMat4 h ∧
      (∀ i : Fin 4, higgsCopyMat4 h i i = 0) ∧
      ((List.finRange 4).flatMap fun i =>
        (List.finRange 4).filter fun j => decide (higgsCopyMat4 h i j ≠ 0)).length = 2 ∧
      Module.finrank ℝ (LinearMap.range ((higgsCopyMat4 h).map (Int.cast : ℤ → ℝ)).mulVecLin) = 2 := by
    intro h hh
    rcases higgsCopyMat4_skew_chk h hh with ⟨hskZ, hdZ, hcnt, hpfZ, i0, j0, _, hijZ, _⟩
    refine ⟨hskZ, hdZ, hcnt, ?_⟩
    let MR : Matrix (Fin 4) (Fin 4) ℝ := (higgsCopyMat4 h).map (Int.cast : ℤ → ℝ)
    have hskR : MRᵀ = -MR := by
      ext i j
      have hij := congrFun (congrFun hskZ i) j
      simp only [MR, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply] at hij ⊢
      exact_mod_cast hij
    have hpfR : pfaffian4 MR = 0 := by
      simp only [pfaffian4, MR, Matrix.map_apply]
      exact_mod_cast hpfZ
    have hneR : MR ≠ 0 := by
      intro h0
      apply hijZ
      have h0ij := congrFun (congrFun h0 i0) j0
      simp only [MR, Matrix.map_apply, Matrix.zero_apply, Int.cast_eq_zero] at h0ij
      exact h0ij
    exact skew4_pf_zero_ne_zero_rank_two MR hskR hpfR hneR
  rcases a3CopyMat4_chk with ⟨ha3_len, ha3_props, ha4p, ha4m, ha0, ha_k⟩
  have ha3_full : ∀ a ∈ a3Roots12,
      Matrix.trace (a3CopyMat4 a) = 0 ∧
      (∀ i : Fin 4, a3CopyMat4 a i i = 0) ∧
      ((List.finRange 4).flatMap fun i =>
        (List.finRange 4).filter fun j => decide (a3CopyMat4 a i j ≠ 0)).length = 1 ∧
      Module.finrank ℝ (LinearMap.range ((a3CopyMat4 a).map (Int.cast : ℤ → ℝ)).mulVecLin) = 1 := by
    intro a ha
    rcases ha3_props a ha with ⟨htr, hd0, hcnt, i, j, _, hsgn, hzero⟩
    refine ⟨htr, hd0, hcnt, ?_⟩
    let AR : Matrix (Fin 4) (Fin 4) ℝ := (a3CopyMat4 a).map (Int.cast : ℤ → ℝ)
    have hnzZ : a3CopyMat4 a i j ≠ 0 := by
      rcases hsgn with h1 | h1 <;> rw [h1] <;> norm_num
    have hnzR : AR i j ≠ 0 := by
      simp only [AR, Matrix.map_apply, ne_eq, Int.cast_eq_zero]
      exact hnzZ
    have hzeroR : ∀ p q : Fin 4, (p ≠ i ∨ q ≠ j) → AR p q = 0 := by
      intro p q hpq
      simp only [AR, Matrix.map_apply, hzero p q hpq, Int.cast_zero]
    exact single_entry_mat_rank_one AR i j hnzR hzeroR
  rcases a3Cartan3_chk with ⟨hqv5, hqf1, hqf2, hcopy_diag, ha15_len, ha15_tr⟩
  rcases r_nu4_chk with ⟨hnu_mem, hnu_sp, hnu_c1, hnu_c2, hnu_t3, hnu_y, hnu_uniq, _, hnu15, hnu2a, hnu2b⟩
  have hnu_q : qT3L r_nu4 = 0 ∧ qY r_nu4 = 0 := by
    have hpc := pairQ_charges_eq r_nu4
    refine ⟨?_, ?_⟩
    · have h1 := hpc.1
      change qT3L r_nu4 = (EdgeAxes.twoT3 r_nu4 : ℚ) / 2 at h1
      rw [h1, hnu_t3]; norm_num
    · have h4 := hpc.2.2.2.1
      change qY r_nu4 = (EdgeAxes.sixY r_nu4 : ℚ) / 6 at h4
      rw [h4, hnu_y]; norm_num
  rcases e10_nu4_lifts_chk with
    ⟨hv13_eq, hv31_eq, hv22_eq, hv31_sE, hv13_lf, hv31_lf, hv22_lf,
     hnrm13, hnrm31, hnrm22, hd13, hd13n, ha13, hd31, ha31, hd22, ha22, hd13_conj⟩
  rcases E10_RealRoot_SO10_126_WeylDescent with ⟨_, _, _, _, ⟨_, hv126_root, _⟩, _, _⟩
  rw [C10lit_eq_cartanE10] at hv126_root
  have hv13_root : IsRoot (cartanE 10) v_nu4_13 :=
    isRoot_cartanE10_of_sE_fold [9, 8, 7, 6, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1]
      v_nu4_13 v_l10_126 v_nu4_13_to_126_chk hv126_root
  have hv31_root : IsRoot (cartanE 10) v_nu4_31 := by
    rw [hv31_sE, sE_eq_refl]
    exact IsRoot.refl (M := cartanE 10) 9 hv13_root
  exact ⟨⟨h40, h24, hu6, hd6, h12, hu_eq, hd_eq, hq_u, hq_d, hh_rk, ⟨hp2, hm2, hp2_k, hm2_k⟩⟩,
    ⟨higgsNeutral12_real_span_skew, skew4_real_decoupling_nogo⟩,
    E8_cross_channels_vanish,
    ⟨⟨ha3_len, ha15_len, ha3_full, ⟨ha4p, ha4m, ha0, ha_k⟩⟩,
     ⟨hqv5, hqf1, hqf2, hcopy_diag, ha15_tr⟩,
     a3Adj15_real_span_traceless,
     traceless4_diagonal_decoupling_nogo⟩,
    ⟨⟨hnu_mem, hnu_sp, hnu_c1, hnu_c2, hnu_t3, hnu_y, hnu_q.1, hnu_q.2, hnu_uniq, hnu15, hnu2a, hnu2b⟩,
     ⟨hv13_eq, hv13_lf.1, hv13_lf.2.1, hv13_lf.2.2, hnrm13, hv13_root, hd13, hd13n, ha13, hd13_conj⟩,
     ⟨hv31_eq, hv31_sE, hv31_lf.1, hv31_lf.2.1, hnrm31, hv31_root, hd31, ha31⟩,
     ⟨hv22_eq, hv22_lf.1, hv22_lf.2.1, hnrm22, hd22, ha22⟩,
     E10_A4_singlet_Qv5_identity⟩⟩



/-! ## Axiom verification -/

#print axioms ThreeGenerations_FourWaySplit_E13Phi8_And_ChiralityObstruction
#print axioms E8_Copy4_Decoupling_NoGo_And_E10_Escape

end Physics.Particles.ThreeGenerations
