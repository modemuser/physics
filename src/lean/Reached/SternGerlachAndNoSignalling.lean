import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.Copy1GaugeAlgebra
import Physics.Particles.SpinorAndDirac
import Physics.SpaceTime.WebBoostAndDwell
import Reached.UncertaintyAndEhrenfest
import Physics.SpaceTime.BellAndSpeedLimit

/-!
# `E_{12}` Stern-Gerlach Splitting, `E_{10}` Boost Kinematics, and Bipartite Partial-Trace No-Signalling

**Records:** CRY-098, CRY-426, CRY-429
**Shows:**
- Proves the main results (cInner_self_eq', cInner_smul_right', cInner_adjoint', cInner_self_eq4, su2_axis_unitary, two_S_spin_laws, trace_S_op_zero_and_gamma5, trace_reindex') on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.SternGerlachAndNoSignalling

open Matrix BigOperators
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.Stack.RecurrenceAndLadder
  Physics.SpaceTime.Core
  Physics.Particles.Copy1GaugeAlgebra
  Physics.Particles.SpinorAndDirac
  Physics.SpaceTime.WebBoostAndDwell
  Reached.UncertaintyAndEhrenfest
  Physics.SpaceTime.BellAndSpeedLimit

/-! ## Local Complex Inner Product and SU(2) Axis Unitary Helpers -/

private lemma cInner_self_eq' {n : Type*} [Fintype n] (u : n → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private lemma cInner_smul_right' {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner u (a • v) = a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma cInner_adjoint' {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    cInner (A *ᵥ u) v = cInner u (Aᴴ *ᵥ v) := by
  simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma cInner_self_eq4 {n : Type*} [Fintype n] (u : n → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private lemma su2_axis_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hAh : Aᴴ = A) (hAsq : A * A = 1) (s : ℂ)
    (hs_star : star s = s) (hs_sq : s * s = 1) (α : ℝ) :
    let U := (Real.cos α : ℂ) • (1 : Matrix n n ℂ) + (s * Complex.I * (Real.sin α : ℂ)) • A
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have hUdag : Uᴴ = (Real.cos α : ℂ) • (1 : Matrix n n ℂ) -
      (s * Complex.I * (Real.sin α : ℂ)) • A := by
    dsimp only [U]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hAh]
    have hc : star (Real.cos α : ℂ) = (Real.cos α : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hd : star (s * Complex.I * (Real.sin α : ℂ)) = -(s * Complex.I * (Real.sin α : ℂ)) := by
      simp only [star_mul', hs_star, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hc, hd, neg_smul, sub_eq_add_neg]
  have hcs : (Real.cos α : ℂ) * (Real.cos α : ℂ) +
      (Real.sin α : ℂ) * (Real.sin α : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hcoef : -((s * Complex.I * (Real.sin α : ℂ)) * (s * Complex.I * (Real.sin α : ℂ))) =
      (Real.sin α : ℂ) * (Real.sin α : ℂ) := by
    calc -((s * Complex.I * (Real.sin α : ℂ)) * (s * Complex.I * (Real.sin α : ℂ)))
        = -(s * s) * (Complex.I * Complex.I) * ((Real.sin α : ℂ) * (Real.sin α : ℂ)) := by ring
      _ = -1 * (-1) * ((Real.sin α : ℂ) * (Real.sin α : ℂ)) := by rw [hs_sq, Complex.I_mul_I]
      _ = (Real.sin α : ℂ) * (Real.sin α : ℂ) := by ring
  constructor
  · rw [hUdag]
    dsimp only [U]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, hAsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix n n ℂ) i j * hcs + (1 : Matrix n n ℂ) i j * hcoef
  · rw [hUdag]
    dsimp only [U]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, hAsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix n n ℂ) i j * hcs + (1 : Matrix n n ℂ) i j * hcoef


/-! ## §6 `E_{12}` Stern-Gerlach `2`-Beam Spin Splitting (`CRY-171`) and `E_{10}` Time Dilation & Velocity Addition (`CRY-149`, `CRY-094`) -/

/-- Explicit index equivalence `Fin 2 × Fin 2 ≃ Fin 4` (`(i1, i2) ↦ 2 * i1 + i2`). -/
def e2x2To4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)


/-- Spin-`1/2` operator `S(n) = ∑ a, n_a (i J_su2 a)` on `Fin 2 × Fin 2` from `E_{12}` `J_su2`. -/
noncomputable def S_op_2x2 (n : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ a : Fin 3, (n a : ℂ) • (Complex.I • J_su2 a)

/-- Spin-`1/2` operator `S_op n : Matrix (Fin 4) (Fin 4) ℂ` reindexed to `ℂ^4`. -/
noncomputable def S_op (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex e2x2To4 e2x2To4 (S_op_2x2 n)

/-- Chiral Dirac operator `gamma5_4` reindexed to `Matrix (Fin 4) (Fin 4) ℂ`. -/
def gamma5_Fin4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex e2x2To4 e2x2To4 gamma5_4

/-- Stern-Gerlach `+1/2` spin projector `P_+(n) = (1 + 2 S_op n) / 2` on `ℂ^4`. -/
noncomputable def sgProjPlus (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 + (2 : ℂ) • S_op n)

/-- Stern-Gerlach `-1/2` spin projector `P_-(n) = (1 - 2 S_op n) / 2` on `ℂ^4`. -/
noncomputable def sgProjMinus (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 - (2 : ℂ) • S_op n)

private lemma two_S_spin_laws :
    (∀ a : Fin 3, ((2 : ℂ) • S_spin a)ᴴ = (2 : ℂ) • S_spin a) ∧
    (∀ a : Fin 3, ((2 : ℂ) • S_spin a) * ((2 : ℂ) • S_spin a) = 1) ∧
    (∀ a b : Fin 3, a ≠ b →
      ((2 : ℂ) • S_spin a) * ((2 : ℂ) • S_spin b) =
        -(((2 : ℂ) • S_spin b) * ((2 : ℂ) • S_spin a))) ∧
    (∀ a : Fin 3, ((2 : ℂ) • S_spin a) * gamma5_4 = gamma5_4 * ((2 : ℂ) • S_spin a)) := by
  obtain ⟨hW1, hW2, hg5, hj0, hj1, hj2, _, _, _⟩ := W_chiral_unitary_and_pauli
  have h2S_eq : ∀ a : Fin 3, (2 : ℂ) • S_spin a = (2 * Complex.I) • J_su2 a := fun a => by
    unfold S_spin; rw [smul_smul]
  have hconj : ∀ (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      W_chiralᴴ * A * W_chiral = B → A = W_chiral * B * W_chiralᴴ := by
    intro A B h
    calc A = (W_chiral * W_chiralᴴ) * A * (W_chiral * W_chiralᴴ) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
      _ = W_chiral * (W_chiralᴴ * A * W_chiral) * W_chiralᴴ := by simp only [Matrix.mul_assoc]
      _ = W_chiral * B * W_chiralᴴ := by rw [h]
  have hmul_conj : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (W_chiral * A * W_chiralᴴ) * (W_chiral * B * W_chiralᴴ) = W_chiral * (A * B) * W_chiralᴴ := by
    intro A B
    calc (W_chiral * A * W_chiralᴴ) * (W_chiral * B * W_chiralᴴ)
        = W_chiral * A * (W_chiralᴴ * W_chiral) * B * W_chiralᴴ := by simp only [Matrix.mul_assoc]
      _ = W_chiral * (A * B) * W_chiralᴴ := by rw [hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h0 := hconj _ _ hj0
  have h1 := hconj _ _ hj1
  have h2 := hconj _ _ hj2
  have hg := hconj _ _ hg5
  have hJh := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac.2.2.2.2.2.1.1
  have hgJ := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac.2.2.2.2.2.2.1.2.2.2.2
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hHerm : ∀ a : Fin 3, ((2 : ℂ) • S_spin a)ᴴ = (2 : ℂ) • S_spin a := by
    intro a
    unfold S_spin
    rw [smul_smul, Matrix.conjTranspose_smul, (hJh a).1]
    have hc : star (2 * Complex.I) = -(2 * Complex.I) := by
      rw [star_mul', Complex.star_def, Complex.conj_I, map_ofNat]; ring
    rw [hc, neg_smul, smul_neg, neg_neg]
  have hSq : ∀ a : Fin 3, ((2 : ℂ) • S_spin a) * ((2 : ℂ) • S_spin a) = 1 := by
    intro a
    rw [h2S_eq a]
    rcases hfin3 a with rfl | rfl | rfl
    · rw [h0, hmul_conj, giC3_mul, giC3_eq_of_bool (Br := 1) (Bi := 0) (by decide) (by decide),
        giC3_one, Matrix.mul_one, hW2]
    · rw [h1, hmul_conj, giC3_mul, giC3_eq_of_bool (Br := 1) (Bi := 0) (by decide) (by decide),
        giC3_one, Matrix.mul_one, hW2]
    · rw [h2, hmul_conj, giC3_mul, giC3_eq_of_bool (Br := 1) (Bi := 0) (by decide) (by decide),
        giC3_one, Matrix.mul_one, hW2]
  have hAnti : ∀ a b : Fin 3, a ≠ b →
      ((2 : ℂ) • S_spin a) * ((2 : ℂ) • S_spin b) =
        -(((2 : ℂ) • S_spin b) * ((2 : ℂ) • S_spin a)) := by
    intro a b hab
    rw [h2S_eq a, h2S_eq b]
    rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl <;> first
      | exact absurd rfl hab
      | (try rw [h0]); (try rw [h1]); (try rw [h2]);
        rw [hmul_conj, hmul_conj, ← Matrix.neg_mul, ← Matrix.mul_neg]
        congr 2
        rw [giC3_mul, giC3_mul, giC3_neg]
        exact giC3_eq_of_bool (by decide) (by decide)
  have hG5 : ∀ a : Fin 3, ((2 : ℂ) • S_spin a) * gamma5_4 = gamma5_4 * ((2 : ℂ) • S_spin a) := by
    intro a
    rw [h2S_eq a, Matrix.smul_mul, Matrix.mul_smul, (hgJ a).1]
  exact ⟨hHerm, hSq, hAnti, hG5⟩

private lemma trace_S_op_zero_and_gamma5 :
    Matrix.trace gamma5_4 = 0 ∧
    (∀ a : Fin 3, Matrix.trace (S_spin a) = 0 ∧ Matrix.trace (S_spin a * gamma5_4) = 0) := by
  obtain ⟨_, hW2, hg5, hj0, hj1, hj2, _, _, _⟩ := W_chiral_unitary_and_pauli
  have htr_conj : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Matrix.trace M = Matrix.trace (W_chiralᴴ * M * W_chiral) := fun M => by
    calc Matrix.trace M = Matrix.trace (M * (W_chiral * W_chiralᴴ)) := by rw [hW2, Matrix.mul_one]
      _ = Matrix.trace ((M * W_chiral) * W_chiralᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (W_chiralᴴ * (M * W_chiral)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (W_chiralᴴ * M * W_chiral) := by simp only [Matrix.mul_assoc]
  have htr_giC3 : ∀ (Ar Ai : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ),
      Matrix.trace Ar = 0 → Matrix.trace Ai = 0 → Matrix.trace (giC3 Ar Ai) = 0 := by
    intro Ar Ai hr hi
    have htr : Matrix.trace (giC3 Ar Ai) =
        ((Matrix.trace Ar : ℤ) : ℂ) + Complex.I * ((Matrix.trace Ai : ℤ) : ℂ) := by
      simp only [giC3, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, Int.cast_sum, Finset.sum_add_distrib, Finset.mul_sum]
    rw [htr, hr, hi, Int.cast_zero, mul_zero, add_zero]
  have htg5 : Matrix.trace gamma5_4 = 0 := by
    rw [htr_conj, hg5]
    exact htr_giC3 _ _ (by decide) (by decide)
  refine ⟨htg5, fun a => ?_⟩
  have h2S : Matrix.trace ((2 * Complex.I) • J_su2 a) = 0 ∧
      Matrix.trace (((2 * Complex.I) • J_su2 a) * gamma5_4) = 0 := by
    have hmul_w : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        W_chiralᴴ * (M * gamma5_4) * W_chiral =
          (W_chiralᴴ * M * W_chiral) * (W_chiralᴴ * gamma5_4 * W_chiral) := fun M => by
      calc W_chiralᴴ * (M * gamma5_4) * W_chiral
          = W_chiralᴴ * M * (W_chiral * W_chiralᴴ) * gamma5_4 * W_chiral := by
              rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (W_chiralᴴ * M * W_chiral) * (W_chiralᴴ * gamma5_4 * W_chiral) := by
              simp only [Matrix.mul_assoc]
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 a with rfl | rfl | rfl
    · constructor
      · rw [htr_conj, hj0]; exact htr_giC3 _ _ (by decide) (by decide)
      · rw [htr_conj, hmul_w, hj0, hg5, giC3_mul]; exact htr_giC3 _ _ (by decide) (by decide)
    · constructor
      · rw [htr_conj, hj1]; exact htr_giC3 _ _ (by decide) (by decide)
      · rw [htr_conj, hmul_w, hj1, hg5, giC3_mul]; exact htr_giC3 _ _ (by decide) (by decide)
    · constructor
      · rw [htr_conj, hj2]; exact htr_giC3 _ _ (by decide) (by decide)
      · rw [htr_conj, hmul_w, hj2, hg5, giC3_mul]; exact htr_giC3 _ _ (by decide) (by decide)
  have hS_eq : (2 : ℂ) • S_spin a = (2 * Complex.I) • J_su2 a := by
    unfold S_spin; rw [smul_smul]
  have hs1 : Matrix.trace (S_spin a) = 0 := by
    have h0 : (2 : ℂ) * Matrix.trace (S_spin a) = 0 := by
      rw [← smul_eq_mul, ← Matrix.trace_smul, hS_eq, h2S.1]
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hs2 : Matrix.trace (S_spin a * gamma5_4) = 0 := by
    have h0 : (2 : ℂ) * Matrix.trace (S_spin a * gamma5_4) = 0 := by
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hS_eq, h2S.2]
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  exact ⟨hs1, hs2⟩

private lemma trace_reindex' {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix m m ℂ) : Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

/-- **Headline Theorem 6 (`CleanCrystal_SternGerlach_E12Spin_And_E10_TimeDilation_VelocityAddition`, `CRY-171`, `CRY-149`, `CRY-094`, `shape, not a result`):**
1. **Stern-Gerlach `2`-Outcome Spin Along Any Spatial Axis `n ∈ S^2` (`CRY-171`):**
   - For EVERY spatial direction `n : Fin 3 → ℝ` with `dot3R n n = 1`, `S_op n` on `ℂ^4` (built
     directly from `E_{12}` `J_su2 0..2`) is Hermitian, satisfies `(2 • S_op n)^2 = 1` (spectrum
     strictly `{+1/2, -1/2}`), and its orthogonal projectors `P_±(n) = (1 ± 2 S_op n) / 2` obey
     `P_±^2 = P_±`, `P_+ P_- = 0`, `P_+ + P_- = 1`, and `Matrix.trace (P_± n) = 2`, splitting `ℂ^4`
     with `gamma5_Fin4` into `1` left-Weyl + `1` right-Weyl state per Stern-Gerlach beam.
   - Proves the exact sequential Stern-Gerlach Malus law `P_+ n * P_+ m * P_+ n = ((1 + n.m)/2) • P_+ n`
     and Born beam-passing probability `cNormSq (P_+ m *ᵥ ψ) = (1 + n.m) / 2` for every unit `n, m`.
2. **`E_{10}` Exact Time Dilation & Relativistic Velocity Addition (`CRY-149`, `CRY-094`):**
   - On every timelike `E_{10}` light-cone displacement `(l, f)` (`l > 0, f > 0`) with Minkowski
     coordinates `(t, x) = toMinkowski (l, f)` and speed `v = x / t`: `t > 0`, `|v| < 1`, proper time
     satisfies the exact dilation law `Real.sqrt (2 * l * f) = t * Real.sqrt (1 - v^2)` (strictly `< t`
     whenever `v ≠ 0`), and remains invariant under every `B_lc η`.
   - Under `e10Boost` `B_lc η` (`u = Real.tanh η`, `|u| < 1`), the boosted speed `v' = x' / t'` satisfies
     Einstein's exact velocity-addition law `v' = (v + u) / (1 + v * u)` and `|v'| < 1`. -/
theorem CleanCrystal_SternGerlach_E12Spin_And_E10_TimeDilation_VelocityAddition :
    ((∀ n : Fin 3 → ℝ, (S_op n)ᴴ = S_op n ∧ S_op n * gamma5_Fin4 = gamma5_Fin4 * S_op n) ∧
      (∀ n m : Fin 3 → ℝ,
        ((2 : ℂ) • S_op n) * ((2 : ℂ) • S_op m) + ((2 : ℂ) • S_op m) * ((2 : ℂ) • S_op n) =
          ((2 * dot3R n m : ℝ) : ℂ) • 1) ∧
      (∀ n : Fin 3 → ℝ, dot3R n n = 1 →
        ((2 : ℂ) • S_op n) * ((2 : ℂ) • S_op n) = 1 ∧
        (sgProjPlus n)ᴴ = sgProjPlus n ∧ (sgProjMinus n)ᴴ = sgProjMinus n ∧
        sgProjPlus n * sgProjPlus n = sgProjPlus n ∧
        sgProjMinus n * sgProjMinus n = sgProjMinus n ∧
        sgProjPlus n * sgProjMinus n = 0 ∧ sgProjPlus n + sgProjMinus n = 1 ∧
        Matrix.trace (sgProjPlus n) = 2 ∧ Matrix.trace (sgProjMinus n) = 2 ∧
        Matrix.trace (sgProjPlus n * ((1 / 2 : ℂ) • (1 + gamma5_Fin4))) = 1 ∧
        Matrix.trace (sgProjPlus n * ((1 / 2 : ℂ) • (1 - gamma5_Fin4))) = 1) ∧
      (∀ n m : Fin 3 → ℝ, dot3R n n = 1 → dot3R m m = 1 →
        sgProjPlus n * sgProjPlus m * sgProjPlus n = (((1 + dot3R n m) / 2 : ℝ) : ℂ) • sgProjPlus n ∧
        (∀ ψ : Fin 4 → ℂ, cNormSq ψ = 1 → S_op n *ᵥ ψ = (1 / 2 : ℂ) • ψ →
          sgProjPlus n *ᵥ ψ = ψ ∧ cNormSq (sgProjPlus m *ᵥ ψ) = (1 + dot3R n m) / 2))) ∧
    ((∀ l f : ℝ, 0 < l → 0 < f →
        let tx := toMinkowski (l, f)
        let v := tx.2 / tx.1
        0 < tx.1 ∧ |v| < 1 ∧
        Real.sqrt (2 * l * f) = tx.1 * Real.sqrt (1 - v ^ 2) ∧
        (l ≠ f → v ≠ 0 ∧ Real.sqrt (2 * l * f) < tx.1)) ∧
      (∀ (η l f : ℝ), 0 < l → 0 < f →
        let tx := toMinkowski (l, f)
        let tx' := toMinkowski (B_lc η (l, f))
        let u := Real.tanh η
        let v := tx.2 / tx.1
        let v' := tx'.2 / tx'.1
        tx' = B_lorentz η tx ∧
        0 < tx'.1 ∧ |u| < 1 ∧ 1 + v * u ≠ 0 ∧
        v' = (v + u) / (1 + v * u) ∧
        |v'| < 1 ∧
        Real.sqrt (2 * (B_lc η (l, f)).1 * (B_lc η (l, f)).2) = Real.sqrt (2 * l * f) ∧
        Real.sqrt (2 * l * f) = tx'.1 * Real.sqrt (1 - v' ^ 2))) := by
  obtain ⟨h2Sh, h2Ssq, h2Santi, h2Sg5⟩ := two_S_spin_laws
  obtain ⟨htg5, htS⟩ := trace_S_op_zero_and_gamma5
  have hre_mul : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Matrix.reindex e2x2To4 e2x2To4 A * Matrix.reindex e2x2To4 e2x2To4 B =
        Matrix.reindex e2x2To4 e2x2To4 (A * B) := fun A B =>
    ((Matrix.reindexAlgEquiv ℂ ℂ e2x2To4).map_mul A B).symm
  have hre_add : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Matrix.reindex e2x2To4 e2x2To4 A + Matrix.reindex e2x2To4 e2x2To4 B =
        Matrix.reindex e2x2To4 e2x2To4 (A + B) := fun A B =>
    ((Matrix.reindexAlgEquiv ℂ ℂ e2x2To4).map_add A B).symm
  have hre_smul : ∀ (c : ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      Matrix.reindex e2x2To4 e2x2To4 (c • A) = c • Matrix.reindex e2x2To4 e2x2To4 A := fun _ _ => rfl
  have hre_one : Matrix.reindex e2x2To4 e2x2To4 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 :=
    (Matrix.reindexAlgEquiv ℂ ℂ e2x2To4).map_one
  have hS_op_conj_re : ∀ n : Fin 3 → ℝ, (S_op n)ᴴ = S_op n := by
    intro n
    unfold S_op S_op_2x2
    have hre : ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (Matrix.reindex e2x2To4 e2x2To4 A)ᴴ = Matrix.reindex e2x2To4 e2x2To4 Aᴴ := fun A => by
      ext i j; simp [Matrix.reindex_apply, Matrix.conjTranspose_apply]
    rw [hre]
    congr 1
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : (Complex.I • J_su2 a)ᴴ = Complex.I • J_su2 a := by
      have h := h2Sh a
      have hs : (1 / 2 : ℂ) • ((2 : ℂ) • S_spin a) = S_spin a := by rw [smul_smul]; norm_num
      change (S_spin a)ᴴ = S_spin a
      rw [← hs, Matrix.conjTranspose_smul, h]
      simp
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ha]
  have hS_op_g5 : ∀ n : Fin 3 → ℝ, S_op n * gamma5_Fin4 = gamma5_Fin4 * S_op n := by
    intro n
    unfold S_op gamma5_Fin4
    rw [hre_mul, hre_mul]
    congr 1
    unfold S_op_2x2
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    have hs : (1 / 2 : ℂ) • ((2 : ℂ) • S_spin a) = Complex.I • J_su2 a := by
      unfold S_spin; rw [smul_smul]; norm_num
    rw [← hs, Matrix.smul_mul, Matrix.mul_smul, h2Sg5 a]
  have hAnti2 : ∀ n m : Fin 3 → ℝ,
      ((2 : ℂ) • S_op n) * ((2 : ℂ) • S_op m) + ((2 : ℂ) • S_op m) * ((2 : ℂ) • S_op n) =
        ((2 * dot3R n m : ℝ) : ℂ) • 1 := by
    intro n m
    set T : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun a => (2 : ℂ) • S_spin a
    have hTsq : ∀ a : Fin 3, T a * T a = 1 := h2Ssq
    have hTanti : ∀ a b : Fin 3, a ≠ b → T a * T b = -(T b * T a) := h2Santi
    have h2S_eq : (2 : ℂ) • S_op_2x2 n = ∑ a : Fin 3, (n a : ℂ) • T a := by
      unfold S_op_2x2
      dsimp only [T]
      unfold S_spin
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => by simp only [smul_smul]; congr 1; ring
    have h2S_eq_m : (2 : ℂ) • S_op_2x2 m = ∑ b : Fin 3, (m b : ℂ) • T b := by
      unfold S_op_2x2
      dsimp only [T]
      unfold S_spin
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => by simp only [smul_smul]; congr 1; ring
    have heq2 : (∑ a : Fin 3, (n a : ℂ) • T a) * (∑ b : Fin 3, (m b : ℂ) • T b) +
          (∑ b : Fin 3, (m b : ℂ) • T b) * (∑ a : Fin 3, (n a : ℂ) • T a) =
        ((2 * dot3R n m : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun b a => ((m b : ℂ) * (n a : ℂ)) • (T a * T b))]
      rw [← Finset.sum_add_distrib]
      have hdiag : ∀ a : Fin 3,
          (∑ b : Fin 3, ((m b : ℂ) * (n a : ℂ)) • (T a * T b) +
           ∑ b : Fin 3, ((n a : ℂ) * (m b : ℂ)) • (T b * T a)) =
          ((2 * (n a * m a) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        intro a
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single a]
        · rw [hTsq a]
          ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
        · intro b _ hb
          rw [hTanti a b (Ne.symm hb), smul_neg, mul_comm (m b : ℂ) (n a : ℂ)]
          abel
        · intro ha; exact absurd (Finset.mem_univ a) ha
      calc ∑ a : Fin 3, (∑ b : Fin 3, ((m b : ℂ) * (n a : ℂ)) • (T a * T b) +
              ∑ b : Fin 3, ((n a : ℂ) * (m b : ℂ)) • (T b * T a))
          = ∑ a : Fin 3, ((2 * (n a * m a) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
              Finset.sum_congr rfl fun a _ => hdiag a
        _ = (∑ a : Fin 3, ((2 * (n a * m a) : ℝ) : ℂ)) • 1 := Finset.sum_smul.symm
        _ = ((2 * dot3R n m : ℝ) : ℂ) • 1 := by
              congr 1; unfold dot3R; push_cast; rw [Finset.mul_sum]
    have hre1 : (2 : ℂ) • S_op n = Matrix.reindex e2x2To4 e2x2To4 ((2 : ℂ) • S_op_2x2 n) := rfl
    have hre2 : (2 : ℂ) • S_op m = Matrix.reindex e2x2To4 e2x2To4 ((2 : ℂ) • S_op_2x2 m) := rfl
    rw [hre1, hre2, hre_mul, hre_mul, hre_add, h2S_eq, h2S_eq_m, heq2, hre_smul, hre_one]
  have htr_S : ∀ n : Fin 3 → ℝ, Matrix.trace (S_op n) = 0 ∧ Matrix.trace (S_op n * gamma5_Fin4) = 0 := by
    intro n
    have h1 : Matrix.trace (S_op n) = Matrix.trace (S_op_2x2 n) := trace_reindex' e2x2To4 _
    have h2 : Matrix.trace (S_op n * gamma5_Fin4) = Matrix.trace (S_op_2x2 n * gamma5_4) := by
      unfold S_op gamma5_Fin4
      rw [hre_mul]
      exact trace_reindex' e2x2To4 _
    rw [h1, h2]
    unfold S_op_2x2
    constructor
    · rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Matrix.trace_smul, show Complex.I • J_su2 a = S_spin a from rfl, (htS a).1, smul_zero]
    · rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, show Complex.I • J_su2 a = S_spin a from rfl,
        (htS a).2, smul_zero]
  have hunit_sq : ∀ n : Fin 3 → ℝ, dot3R n n = 1 → ((2 : ℂ) • S_op n) * ((2 : ℂ) • S_op n) = 1 := by
    intro n hn
    have h := hAnti2 n n
    rw [hn, mul_one] at h
    have h2 : (2 : ℂ) • (((2 : ℂ) • S_op n) * ((2 : ℂ) • S_op n)) = (2 : ℂ) • 1 := by
      rw [two_smul]; simpa using h
    ext i j
    have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hij
  have hWeb := E10_Web_Boost_Rapidity_ProperTime_And_MassShell
  refine ⟨⟨fun n => ⟨hS_op_conj_re n, hS_op_g5 n⟩, hAnti2, ?_, ?_⟩, ?_⟩
  · intro n hn
    set A := (2 : ℂ) • S_op n
    have hAsq : A * A = 1 := hunit_sq n hn
    have hAh : Aᴴ = A := by
      dsimp only [A]; rw [Matrix.conjTranspose_smul, hS_op_conj_re n]; simp
    have hPp_h : (sgProjPlus n)ᴴ = sgProjPlus n := by
      unfold sgProjPlus; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_one, ← show A = (2 : ℂ) • S_op n from rfl, hAh]; simp
    have hPm_h : (sgProjMinus n)ᴴ = sgProjMinus n := by
      unfold sgProjMinus; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, ← show A = (2 : ℂ) • S_op n from rfl, hAh]; simp
    have hPp_sq : sgProjPlus n * sgProjPlus n = sgProjPlus n := by
      unfold sgProjPlus
      rw [← show A = (2 : ℂ) • S_op n from rfl]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hAsq]
      module
    have hPm_sq : sgProjMinus n * sgProjMinus n = sgProjMinus n := by
      unfold sgProjMinus
      rw [← show A = (2 : ℂ) • S_op n from rfl]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hAsq]
      module
    have hPpm : sgProjPlus n * sgProjMinus n = 0 := by
      unfold sgProjPlus sgProjMinus
      rw [← show A = (2 : ℂ) • S_op n from rfl]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hAsq]
      module
    have hsum : sgProjPlus n + sgProjMinus n = 1 := by
      unfold sgProjPlus sgProjMinus
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have htr1 : Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℂ) = 4 := by
      rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    have htrA : Matrix.trace A = 0 := by
      dsimp only [A]; rw [Matrix.trace_smul, (htr_S n).1, smul_zero]
    have htrPp : Matrix.trace (sgProjPlus n) = 2 := by
      unfold sgProjPlus
      rw [Matrix.trace_smul, Matrix.trace_add, htr1, ← show A = (2 : ℂ) • S_op n from rfl, htrA,
        add_zero, smul_eq_mul]
      norm_num
    have htrPm : Matrix.trace (sgProjMinus n) = 2 := by
      unfold sgProjMinus
      rw [Matrix.trace_smul, Matrix.trace_sub, htr1, ← show A = (2 : ℂ) • S_op n from rfl, htrA,
        sub_zero, smul_eq_mul]
      norm_num
    have htg5_fin4 : Matrix.trace gamma5_Fin4 = 0 := by
      unfold gamma5_Fin4; rw [trace_reindex' e2x2To4, htg5]
    have htr_chiral : ∀ s : ℂ, s = 1 ∨ s = -1 →
        Matrix.trace (sgProjPlus n * ((1 / 2 : ℂ) • (1 + s • gamma5_Fin4))) = 1 := by
      intro s _
      unfold sgProjPlus
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add,
        htr1, htg5_fin4, (htr_S n).1, (htr_S n).2, smul_eq_mul]
      ring
    refine ⟨hAsq, hPp_h, hPm_h, hPp_sq, hPm_sq, hPpm, hsum, htrPp, htrPm,
      by simpa using htr_chiral 1 (Or.inl rfl), ?_⟩
    simpa [sub_eq_add_neg, neg_smul] using htr_chiral (-1) (Or.inr rfl)
  · intro n m hn hm
    set A := (2 : ℂ) • S_op n
    set B := (2 : ℂ) • S_op m
    have hAsq : A * A = 1 := hunit_sq n hn
    have hAB : A * B + B * A = ((2 * dot3R n m : ℝ) : ℂ) • 1 := hAnti2 n m
    have hABA : A * B * A = ((2 * dot3R n m : ℝ) : ℂ) • A - B := by
      have h1 : A * B = ((2 * dot3R n m : ℝ) : ℂ) • 1 - B * A := eq_sub_of_add_eq hAB
      rw [h1, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hAsq, Matrix.mul_one]
    have hmalus : sgProjPlus n * sgProjPlus m * sgProjPlus n =
        (((1 + dot3R n m) / 2 : ℝ) : ℂ) • sgProjPlus n := by
      unfold sgProjPlus
      rw [show (2 : ℂ) • S_op n = A from rfl, show (2 : ℂ) • S_op m = B from rfl]
      have hexp : (1 + A) * (1 + B) * (1 + A) =
          (2 : ℂ) • (1 + A) + ((2 * dot3R n m : ℝ) : ℂ) • (1 + A) := by
        have hL : (1 + A) * (1 + B) * (1 + A) =
            (1 + A) * (1 + A) + B + (A * B + B * A) + A * B * A := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
          abel
        have h1A2 : (1 + A) * (1 + A) = (2 : ℂ) • (1 + A) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hAsq]
          module
        rw [hL, h1A2, hAB, hABA]
        module
      simp only [Matrix.smul_mul, Matrix.mul_smul, hexp, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
      module
    refine ⟨hmalus, fun ψ hψnorm hψeig => ?_⟩
    have hPp_v : sgProjPlus n *ᵥ ψ = ψ := by
      unfold sgProjPlus
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hψeig]
      module
    have hPm_h : (sgProjPlus m)ᴴ = sgProjPlus m := by
      unfold sgProjPlus; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hS_op_conj_re m]; simp
    have hPm_sq : sgProjPlus m * sgProjPlus m = sgProjPlus m := by
      have hBsq : B * B = 1 := hunit_sq m hm
      unfold sgProjPlus
      rw [← show B = (2 : ℂ) • S_op m from rfl]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hBsq]
      module
    have hprob : ((cNormSq (sgProjPlus m *ᵥ ψ) : ℝ) : ℂ) = (((1 + dot3R n m) / 2 : ℝ) : ℂ) := by
      calc ((cNormSq (sgProjPlus m *ᵥ ψ) : ℝ) : ℂ)
          = cInner (sgProjPlus m *ᵥ ψ) (sgProjPlus m *ᵥ ψ) := (cInner_self_eq' _).symm
        _ = cInner ψ ((sgProjPlus m * sgProjPlus m) *ᵥ ψ) := by
            rw [cInner_adjoint', hPm_h, Matrix.mulVec_mulVec]
        _ = cInner ψ (sgProjPlus m *ᵥ ψ) := by rw [hPm_sq]
        _ = cInner (sgProjPlus n *ᵥ ψ) (sgProjPlus m *ᵥ (sgProjPlus n *ᵥ ψ)) := by rw [hPp_v]
        _ = cInner ψ ((sgProjPlus n * sgProjPlus m * sgProjPlus n) *ᵥ ψ) := by
            have hPn_h : (sgProjPlus n)ᴴ = sgProjPlus n := by
              unfold sgProjPlus; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
                Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hS_op_conj_re n]; simp
            rw [cInner_adjoint', hPn_h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (((1 + dot3R n m) / 2 : ℝ) : ℂ) * cInner ψ (sgProjPlus n *ᵥ ψ) := by
            rw [hmalus, Matrix.smul_mulVec, cInner_smul_right']
        _ = (((1 + dot3R n m) / 2 : ℝ) : ℂ) := by
            rw [hPp_v, cInner_self_eq', hψnorm, Complex.ofReal_one, mul_one]
    exact ⟨hPp_v, Complex.ofReal_injective hprob⟩
  · have hkin : ∀ l f : ℝ, 0 < l → 0 < f →
        let tx := toMinkowski (l, f)
        let v := tx.2 / tx.1
        0 < tx.1 ∧ |v| < 1 ∧
        Real.sqrt (2 * l * f) = tx.1 * Real.sqrt (1 - v ^ 2) ∧
        (l ≠ f → v ≠ 0 ∧ Real.sqrt (2 * l * f) < tx.1) := by
      intro l f hl hf tx v
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have htpos : 0 < tx.1 := by
        dsimp only [tx, toMinkowski]; positivity
      have hv_abs : |v| < 1 := by
        dsimp only [v, tx, toMinkowski]
        rw [div_div_div_cancel_right₀ hs2.ne', abs_div, abs_of_pos (add_pos hl hf),
          div_lt_one (add_pos hl hf), abs_lt]
        constructor <;> linarith
      have hv2 : v ^ 2 < 1 := by
        rw [sq_lt_one_iff_abs_lt_one]; exact hv_abs
      have hMink := (hWeb.2.2.2.1 0 (fun _ => 0) l f).1
      have hdil : Real.sqrt (2 * l * f) = tx.1 * Real.sqrt (1 - v ^ 2) := by
        have hid : 1 - v ^ 2 = (2 * l * f) / tx.1 ^ 2 := by
          dsimp only [v]
          rw [div_pow, one_sub_div (sq_pos_of_pos htpos).ne', hMink]
        rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq htpos.le]
        field_simp [htpos.ne']
      refine ⟨htpos, hv_abs, hdil, fun hne => ?_⟩
      have hv0 : v ≠ 0 := by
        dsimp only [v, tx, toMinkowski]
        intro h0
        have hsub : (l - f) / Real.sqrt 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right htpos.ne'
        have hsub0 : l - f = 0 := (div_eq_zero_iff.mp hsub).resolve_right hs2.ne'
        exact hne (sub_eq_zero.mp hsub0)
      have hsqrt_lt : Real.sqrt (1 - v ^ 2) < 1 := by
        calc Real.sqrt (1 - v ^ 2) < Real.sqrt 1 :=
              Real.sqrt_lt_sqrt (by linarith [hv2]) (by linarith [sq_pos_of_ne_zero hv0])
          _ = 1 := Real.sqrt_one
      refine ⟨hv0, ?_⟩
      rw [hdil]
      simpa [mul_one] using mul_lt_mul_of_pos_left hsqrt_lt htpos
    refine ⟨hkin, fun η l f hl hf => ?_⟩
    intro tx tx' u v v'
    have hlor : tx' = B_lorentz η tx := hWeb.2.1 η (l, f)
    have hbl_pos : 0 < (B_lc η (l, f)).1 ∧ 0 < (B_lc η (l, f)).2 :=
      ⟨mul_pos (Real.exp_pos η) hl, mul_pos (Real.exp_pos (-η)) hf⟩
    have hk0 := hkin l f hl hf
    have hk1 := hkin (B_lc η (l, f)).1 (B_lc η (l, f)).2 hbl_pos.1 hbl_pos.2
    have hprod : (B_lc η (l, f)).1 * (B_lc η (l, f)).2 = l * f := by
      calc Real.exp η * l * (Real.exp (-η) * f) = (Real.exp η * Real.exp (-η)) * (l * f) := by ring
        _ = 1 * (l * f) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = l * f := one_mul _
    have hu_abs : |u| < 1 := by
      dsimp only [u]; rw [← sq_lt_one_iff_abs_lt_one]; exact (hWeb.2.2.2.2.2 η 0 0).1
    have hden_pos : 0 < 1 + v * u := by
      have h1 := abs_lt.mp hk0.2.1
      have h2 := abs_lt.mp hu_abs
      have hp1 : 0 < (1 + v) * (1 + u) := mul_pos (by linarith [h1.1]) (by linarith [h2.1])
      have hp2 : 0 < (1 - v) * (1 - u) := mul_pos (by linarith [h1.2]) (by linarith [h2.2])
      linarith
    have hcpos : 0 < Real.cosh η := Real.cosh_pos η
    have hadd_v : v' = (v + u) / (1 + v * u) := by
      have ht' : tx'.1 = Real.cosh η * tx.1 + Real.sinh η * tx.2 := by rw [hlor]; rfl
      have hx' : tx'.2 = Real.sinh η * tx.1 + Real.cosh η * tx.2 := by rw [hlor]; rfl
      have htpos : 0 < tx.1 := hk0.1
      have ht'pos : 0 < tx'.1 := hk1.1
      dsimp only [v', v, u]
      rw [ht', hx', Real.tanh_eq_sinh_div_cosh]
      field_simp [ht'pos.ne', htpos.ne', hcpos.ne']
      ring
    refine ⟨hlor, hk1.1, hu_abs, hden_pos.ne', hadd_v, hk1.2.1, ?_, ?_⟩
    · rw [mul_assoc (2 : ℝ) (B_lc η (l, f)).1 (B_lc η (l, f)).2, hprod, ← mul_assoc]
    · have h2 := hk1.2.2.1
      rw [mul_assoc (2 : ℝ) (B_lc η (l, f)).1 (B_lc η (l, f)).2, hprod, ← mul_assoc] at h2
      exact h2

/-! ## §1 Bipartite Partial-Trace No-Signalling (`CRY-098` / `QUA-035`) on `E_{12}` `64D` and Singlet -/

/-- Partial trace over subsystem `B` (`(partialTraceB ρ) i j = ∑ b, ρ (i, b) (j, b)`). -/
def partialTraceB {α β : Type*} [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ∑ b : β, ρ (i, b) (j, b)

/-- Partial trace over subsystem `A` (`(partialTraceA ρ) i j = ∑ a, ρ (a, i) (a, j)`). -/
def partialTraceA {α β : Type*} [Fintype α] (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun i j => ∑ a : α, ρ (a, i) (a, j)

/-- Reindexed `4 x 4` chiral Weyl unitary `W_chiral` on `Fin 4` from Part 3 (`e2x2To4`). -/
noncomputable def W_chiral_Fin4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex e2x2To4 e2x2To4 W_chiral

/-- `E_{12}` `ℂ^4` spin-`1/2` rotation unitary `exp(-i θ S_op n)` along unit axis `n`. -/
noncomputable def U_spin4 (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • ((2 : ℂ) • S_op n)

/-- `E_{12}` Bell-CHSH spin singlet density matrix `|ψ_singlet⟩⟨ψ_singlet|` on `Fin 2 × Fin 2`. -/
noncomputable def rhoSinglet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec psiSinglet (star psiSinglet)

/-- Local qubit Pauli rotation unitary `exp(i φ σ(θ))` built from Part 3's `sigXZ` (`weylPauli2`). -/
noncomputable def U_pauli2 (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos φ : ℂ) • 1 + (Complex.I * (Real.sin φ : ℂ)) • sigXZ θ

private lemma partialTraceB_unitary_inv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (U_B : Matrix β β ℂ) (hUl : U_Bᴴ * U_B = 1) :
    partialTraceB (((1 : Matrix α α ℂ) ⊗ₖ U_B) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ U_B)ᴴ) =
      partialTraceB ρ := by
  ext i j
  simp only [partialTraceB, Matrix.of_apply]
  have hterm : ∀ b : β,
      (((1 : Matrix α α ℂ) ⊗ₖ U_B) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ U_B)ᴴ) (i, b) (j, b) =
        ∑ b2 : β, (∑ b1 : β, U_B b b1 * ρ (i, b1) (j, b2)) * star (U_B b b2) := by
    intro b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ p : α × β,
        (((1 : Matrix α α ℂ) ⊗ₖ U_B) * ρ) (i, b) p = ∑ b1 : β, U_B b b1 * ρ (i, b1) p := by
      intro p
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun b1 _ => ?_
        simp [Matrix.kronecker_apply, Matrix.one_apply]
      · intro i1 _ hi1
        refine Finset.sum_eq_zero fun b1 _ => ?_
        simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hi1]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun b2 _ => ?_
      simp [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply]
    · intro i2 _ hi2
      refine Finset.sum_eq_zero fun b2 _ => ?_
      simp [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hi2]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap1 : (∑ b2 : β, ∑ b : β, ∑ b1 : β, (U_B b b1 * ρ (i, b1) (j, b2)) * star (U_B b b2)) =
      ∑ b2 : β, ∑ b1 : β, (∑ b : β, star (U_B b b2) * U_B b b1) * ρ (i, b1) (j, b2) := by
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_eq_single b1]
  · have hid : (∑ b : β, star (U_B b b1) * U_B b b1) = (U_Bᴴ * U_B) b1 b1 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hid, hUl, Matrix.one_apply_eq, one_mul]
  · intro b2 _ hb2
    have hid : (∑ b : β, star (U_B b b2) * U_B b b1) = (U_Bᴴ * U_B) b2 b1 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hid, hUl, Matrix.one_apply_ne hb2, zero_mul]
  · intro hb1; exact absurd (Finset.mem_univ b1) hb1

private lemma partialTraceA_unitary_inv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (U_A : Matrix α α ℂ) (hUl : U_Aᴴ * U_A = 1) :
    partialTraceA ((U_A ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (U_A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) =
      partialTraceA ρ := by
  ext i j
  simp only [partialTraceA, Matrix.of_apply]
  have hterm : ∀ a : α,
      ((U_A ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (U_A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) (a, i) (a, j) =
        ∑ a2 : α, (∑ a1 : α, U_A a a1 * ρ (a1, i) (a2, j)) * star (U_A a a2) := by
    intro a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ p : α × β,
        ((U_A ⊗ₖ (1 : Matrix β β ℂ)) * ρ) (a, i) p = ∑ a1 : α, U_A a a1 * ρ (a1, i) p := by
      intro p
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [Matrix.kronecker_apply, Matrix.one_apply]
      · intro b1 _ hb1; simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb1]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply]
    · intro b2 _ hb2; simp [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb2]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap1 : (∑ a2 : α, ∑ a : α, ∑ a1 : α, (U_A a a1 * ρ (a1, i) (a2, j)) * star (U_A a a2)) =
      ∑ a2 : α, ∑ a1 : α, (∑ a : α, star (U_A a a2) * U_A a a1) * ρ (a1, i) (a2, j) := by
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_eq_single a1]
  · have hid : (∑ a : α, star (U_A a a1) * U_A a a1) = (U_Aᴴ * U_A) a1 a1 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hid, hUl, Matrix.one_apply_eq, one_mul]
  · intro a2 _ ha2
    have hid : (∑ a : α, star (U_A a a2) * U_A a a1) = (U_Aᴴ * U_A) a2 a1 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hid, hUl, Matrix.one_apply_ne ha2, zero_mul]
  · intro ha1; exact absurd (Finset.mem_univ a1) ha1

private lemma trace_kron_one_mul_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix.trace ((A ⊗ₖ (1 : Matrix β β ℂ)) * ρ) = Matrix.trace (A * partialTraceB ρ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ (i : α) (b : β),
      (∑ i1 : α, ∑ b1 : β, (A ⊗ₖ (1 : Matrix β β ℂ)) (i, b) (i1, b1) * ρ (i1, b1) (i, b)) =
        ∑ i1 : α, A i i1 * ρ (i1, b) (i, b) := by
    intro i b
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [Matrix.kronecker_apply, Matrix.one_apply]
    · intro b1 _ hb1; simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hb1]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  simp only [partialTraceB, Matrix.of_apply, Finset.mul_sum]

private lemma trace_one_kron_mul_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : Matrix β β ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix.trace (((1 : Matrix α α ℂ) ⊗ₖ B) * ρ) = Matrix.trace (B * partialTraceA ρ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hinner : ∀ (i : β) (a : α),
      (∑ a1 : α, ∑ j : β, ((1 : Matrix α α ℂ) ⊗ₖ B) (a, i) (a1, j) * ρ (a1, j) (a, i)) =
        ∑ j : β, B i j * ρ (a, j) (a, i) := by
    intro i a
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.kronecker_apply, Matrix.one_apply]
    · intro a1 _ ha1
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm ha1]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [partialTraceA, Matrix.of_apply, Finset.mul_sum]

/-- **Headline Theorem 1 (`CleanCrystal_BipartiteNoSignalling_PartialTrace_E12AndQubit`, `CRY-098` / `QUA-035`, `shape, not a result`):**
1. **Universal Bipartite Partial-Trace No-Signalling:** On ANY finite composite space `α × β`, `partialTraceB`
   and `partialTraceA` preserve Hermiticity (`ρᴴ = ρ`) and total trace (`Matrix.trace`), satisfy the exact
   marginal expectation identities `Tr((A ⊗ 1) ρ) = Tr(A * partialTraceB ρ)` and
   `Tr((1 ⊗ B) ρ) = Tr(B * partialTraceA ρ)`, and remain identically invariant under ALL local unitaries:
   `partialTraceB ((1 ⊗ U_B) ρ (1 ⊗ U_B)ᴴ) = partialTraceB ρ` and
   `partialTraceA ((U_A ⊗ 1) ρ (U_A ⊗ 1)ᴴ) = partialTraceA ρ`.
2. **`E_{12}` `64D` `ℂ^{16} ⊗ ℂ^4` (`copy1 ⊗ Dirac-spin`) Instantiation:** Bob's chiral unitary `W_chiral_Fin4`
   and ALL `E_{12}` spin-`1/2` rotations `U_spin4 n θ` (`dot3R n n = 1`) leave Alice's `16 × 16` `copy1`
   reduced state `partialTraceB ρ` and every `copy1` expectation (`T_su2 b`, `L_su3 a`, `Y_diag16`) invariant.
3. **`E_{12}` Bell-CHSH Spin Singlet Instantiation (`Fin 2 × Fin 2`):** `rhoSinglet` is Hermitian, unit-trace
   (`1`), maximally mixed on both marginals (`partialTraceB rhoSinglet = (1 / 2) • 1 = partialTraceA rhoSinglet`),
   and invariant under ALL local qubit Pauli unitaries `U_pauli2 θ φ` built from `weylPauli2`. -/
theorem CleanCrystal_BipartiteNoSignalling_PartialTrace_E12AndQubit :
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (ρ : Matrix (α × β) (α × β) ℂ),
      (ρᴴ = ρ → (partialTraceB ρ)ᴴ = partialTraceB ρ ∧ (partialTraceA ρ)ᴴ = partialTraceA ρ) ∧
      (Matrix.trace (partialTraceB ρ) = Matrix.trace ρ ∧ Matrix.trace (partialTraceA ρ) = Matrix.trace ρ) ∧
      (∀ (A : Matrix α α ℂ) (U_B : Matrix β β ℂ), U_Bᴴ * U_B = 1 → U_B * U_Bᴴ = 1 →
        let ρ' := ((1 : Matrix α α ℂ) ⊗ₖ U_B) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ U_B)ᴴ
        partialTraceB ρ' = partialTraceB ρ ∧
        Matrix.trace ((A ⊗ₖ (1 : Matrix β β ℂ)) * ρ') = Matrix.trace (A * partialTraceB ρ)) ∧
      (∀ (B : Matrix β β ℂ) (U_A : Matrix α α ℂ), U_Aᴴ * U_A = 1 → U_A * U_Aᴴ = 1 →
        let ρ' := (U_A ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (U_A ⊗ₖ (1 : Matrix β β ℂ))ᴴ
        partialTraceA ρ' = partialTraceA ρ ∧
        Matrix.trace (((1 : Matrix α α ℂ) ⊗ₖ B) * ρ') = Matrix.trace (B * partialTraceA ρ))) ∧
    ((W_chiral_Fin4ᴴ * W_chiral_Fin4 = 1 ∧ W_chiral_Fin4 * W_chiral_Fin4ᴴ = 1) ∧
      (∀ n : Fin 3 → ℝ, dot3R n n = 1 → ∀ θ : ℝ,
        (U_spin4 n θ)ᴴ * U_spin4 n θ = 1 ∧ U_spin4 n θ * (U_spin4 n θ)ᴴ = 1) ∧
      (∀ (ρ : Matrix (Fin 16 × Fin 4) (Fin 16 × Fin 4) ℂ) (A16 : Matrix (Fin 16) (Fin 16) ℂ),
        let ρ_W := ((1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ W_chiral_Fin4) * ρ *
            ((1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ W_chiral_Fin4)ᴴ
        partialTraceB ρ_W = partialTraceB ρ ∧
        Matrix.trace ((A16 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * ρ_W) = Matrix.trace (A16 * partialTraceB ρ) ∧
        ∀ (n : Fin 3 → ℝ), dot3R n n = 1 → ∀ θ : ℝ,
          let ρ_S := ((1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ U_spin4 n θ) * ρ *
              ((1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ U_spin4 n θ)ᴴ
          partialTraceB ρ_S = partialTraceB ρ ∧
          Matrix.trace ((A16 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * ρ_S) = Matrix.trace (A16 * partialTraceB ρ) ∧
          (∀ b : Fin 3, Matrix.trace ((T_su2 b ⊗ₖ 1) * ρ_S) = Matrix.trace (T_su2 b * partialTraceB ρ)) ∧
          (∀ a : Fin 8, Matrix.trace ((L_su3 a ⊗ₖ 1) * ρ_S) = Matrix.trace (L_su3 a * partialTraceB ρ)) ∧
          Matrix.trace ((Y_diag16 ⊗ₖ 1) * ρ_S) = Matrix.trace (Y_diag16 * partialTraceB ρ))) ∧
    ((rhoSingletᴴ = rhoSinglet ∧ Matrix.trace rhoSinglet = 1 ∧
      partialTraceB rhoSinglet = (1 / 2 : ℂ) • 1 ∧ partialTraceA rhoSinglet = (1 / 2 : ℂ) • 1) ∧
      (∀ θ φ : ℝ, (U_pauli2 θ φ)ᴴ * U_pauli2 θ φ = 1 ∧ U_pauli2 θ φ * (U_pauli2 θ φ)ᴴ = 1) ∧
      (∀ (θ φ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ),
        let ρ' := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_pauli2 θ φ) * rhoSinglet *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_pauli2 θ φ)ᴴ
        partialTraceB ρ' = (1 / 2 : ℂ) • 1 ∧
        Matrix.trace ((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ') = ((1 / 2 : ℂ) * Matrix.trace A))) := by
  have hgen : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (ρ : Matrix (α × β) (α × β) ℂ),
      (ρᴴ = ρ → (partialTraceB ρ)ᴴ = partialTraceB ρ ∧ (partialTraceA ρ)ᴴ = partialTraceA ρ) ∧
      (Matrix.trace (partialTraceB ρ) = Matrix.trace ρ ∧ Matrix.trace (partialTraceA ρ) = Matrix.trace ρ) ∧
      (∀ (A : Matrix α α ℂ) (U_B : Matrix β β ℂ), U_Bᴴ * U_B = 1 → U_B * U_Bᴴ = 1 →
        let ρ' := ((1 : Matrix α α ℂ) ⊗ₖ U_B) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ U_B)ᴴ
        partialTraceB ρ' = partialTraceB ρ ∧
        Matrix.trace ((A ⊗ₖ (1 : Matrix β β ℂ)) * ρ') = Matrix.trace (A * partialTraceB ρ)) ∧
      (∀ (B : Matrix β β ℂ) (U_A : Matrix α α ℂ), U_Aᴴ * U_A = 1 → U_A * U_Aᴴ = 1 →
        let ρ' := (U_A ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (U_A ⊗ₖ (1 : Matrix β β ℂ))ᴴ
        partialTraceA ρ' = partialTraceA ρ ∧
        Matrix.trace (((1 : Matrix α α ℂ) ⊗ₖ B) * ρ') = Matrix.trace (B * partialTraceA ρ)) := by
    intro α β _ _ _ _ ρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hρ
      constructor
      · ext i j
        simp only [Matrix.conjTranspose_apply, partialTraceB, Matrix.of_apply, star_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have h := congrFun (congrFun hρ (i, b)) (j, b)
        simpa [Matrix.conjTranspose_apply] using h
      · ext i j
        simp only [Matrix.conjTranspose_apply, partialTraceA, Matrix.of_apply, star_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h := congrFun (congrFun hρ (a, i)) (a, j)
        simpa [Matrix.conjTranspose_apply] using h
    · constructor
      · simp only [Matrix.trace, Matrix.diag, partialTraceB, Matrix.of_apply]
        exact (Fintype.sum_prod_type (fun p : α × β => ρ p p)).symm
      · simp only [Matrix.trace, Matrix.diag, partialTraceA, Matrix.of_apply]
        rw [Finset.sum_comm]
        exact (Fintype.sum_prod_type (fun p : α × β => ρ p p)).symm
    · intro A U_B hUl _ ρ'
      have hpt : partialTraceB ρ' = partialTraceB ρ := partialTraceB_unitary_inv ρ U_B hUl
      refine ⟨hpt, ?_⟩
      rw [trace_kron_one_mul_eq, hpt]
    · intro B U_A hUl _ ρ'
      have hpt : partialTraceA ρ' = partialTraceA ρ := partialTraceA_unitary_inv ρ U_A hUl
      refine ⟨hpt, ?_⟩
      rw [trace_one_kron_mul_eq, hpt]
  have hBell := CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2
  have hSG := CleanCrystal_SternGerlach_E12Spin_And_E10_TimeDilation_VelocityAddition
  have hWc_u : W_chiral_Fin4ᴴ * W_chiral_Fin4 = 1 ∧ W_chiral_Fin4 * W_chiral_Fin4ᴴ = 1 := by
    have hre_dag : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (Matrix.reindex e2x2To4 e2x2To4 M)ᴴ = Matrix.reindex e2x2To4 e2x2To4 Mᴴ := fun M => by
      ext i j; simp [Matrix.reindex_apply, Matrix.conjTranspose_apply]
    have hre_mul : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        Matrix.reindex e2x2To4 e2x2To4 A * Matrix.reindex e2x2To4 e2x2To4 B =
          Matrix.reindex e2x2To4 e2x2To4 (A * B) := fun A B =>
      ((Matrix.reindexAlgEquiv ℂ ℂ e2x2To4).map_mul A B).symm
    have hre_one : Matrix.reindex e2x2To4 e2x2To4 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 :=
      (Matrix.reindexAlgEquiv ℂ ℂ e2x2To4).map_one
    unfold W_chiral_Fin4
    constructor
    · rw [hre_dag, hre_mul, hBell.2.2.1.1, hre_one]
    · rw [hre_dag, hre_mul, hBell.2.2.1.2.1, hre_one]
  have hUspin_u : ∀ n : Fin 3 → ℝ, dot3R n n = 1 → ∀ θ : ℝ,
      (U_spin4 n θ)ᴴ * U_spin4 n θ = 1 ∧ U_spin4 n θ * (U_spin4 n θ)ᴴ = 1 := by
    intro n hn θ
    set A : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ) • S_op n
    have hAh : Aᴴ = A := by
      dsimp only [A]; rw [Matrix.conjTranspose_smul, (hSG.1.1 n).1]; simp
    have hAsq : A * A = 1 := (hSG.1.2.2.1 n hn).1
    have hEq : U_spin4 n θ = (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((-1 : ℂ) * Complex.I * (Real.sin (θ / 2) : ℂ)) • A := by
      unfold U_spin4
      dsimp only [A]
      ext i j; simp; ring
    rw [hEq]
    exact su2_axis_unitary A hAh hAsq (-1) (by norm_num) (by norm_num) (θ / 2)
  have hSing_props : rhoSingletᴴ = rhoSinglet ∧ Matrix.trace rhoSinglet = 1 ∧
      partialTraceB rhoSinglet = (1 / 2 : ℂ) • 1 ∧ partialTraceA rhoSinglet = (1 / 2 : ℂ) • 1 := by
    have hh : rhoSingletᴴ = rhoSinglet := by
      ext p q
      simp [rhoSinglet, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have htr : Matrix.trace rhoSinglet = 1 := by
      have h1 : Matrix.trace rhoSinglet = cInner psiSinglet psiSinglet := by
        simp [rhoSinglet, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, cInner, mul_comm]
      rw [h1, cInner_self_eq4, hBell.2.2.2.1, Complex.ofReal_one]
    have hssC : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h00 : psiSinglet (0, 0) = 0 := by simp [psiSinglet]
    have h01 : psiSinglet (0, 1) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [psiSinglet]
    have h10 : psiSinglet (1, 0) = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [psiSinglet]
    have h11 : psiSinglet (1, 1) = 0 := by simp [psiSinglet]
    have hstar : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hssInv : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
      simpa using hssC
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hptB : partialTraceB rhoSinglet = (1 / 2 : ℂ) • 1 := by
      ext i j
      simp only [partialTraceB, Matrix.of_apply, rhoSinglet, Matrix.vecMulVec_apply,
        Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      (rcases hfin2 i with rfl | rfl) <;> (rcases hfin2 j with rfl | rfl) <;>
        simp [h00, h01, h10, h11, hstar, hssC, hssInv, Matrix.one_apply]
    have hptA : partialTraceA rhoSinglet = (1 / 2 : ℂ) • 1 := by
      ext i j
      simp only [partialTraceA, Matrix.of_apply, rhoSinglet, Matrix.vecMulVec_apply,
        Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      (rcases hfin2 i with rfl | rfl) <;> (rcases hfin2 j with rfl | rfl) <;>
        simp [h00, h01, h10, h11, hstar, hssC, hssInv, Matrix.one_apply]
    exact ⟨hh, htr, hptB, hptA⟩
  have hSigLaws : ∀ θ : ℝ, (sigXZ θ)ᴴ = sigXZ θ ∧ sigXZ θ * sigXZ θ = 1 := by
    intro θ
    have hp0 := hBell.2.2.1.2.2.2.1
    have hp1 := hBell.2.2.1.2.2.2.2.1
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hz_h : (weylPauli2 0)ᴴ = weylPauli2 0 := by
      ext i j
      rw [Matrix.conjTranspose_apply, hp0]
      fin_cases i <;> fin_cases j <;> simp
    have hx_h : (weylPauli2 1)ᴴ = weylPauli2 1 := by
      ext i j
      rw [Matrix.conjTranspose_apply, hp1]
      fin_cases i <;> fin_cases j <;> simp
    have hz2 : weylPauli2 0 * weylPauli2 0 = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, hp0]
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    have hx2 : weylPauli2 1 * weylPauli2 1 = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, hp1]
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    have hzx : weylPauli2 0 * weylPauli2 1 + weylPauli2 1 * weylPauli2 0 = 0 := by
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        hp0, hp1]
      fin_cases i <;> fin_cases j <;> simp
    constructor
    · unfold sigXZ
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, hz_h, hx_h]
    · unfold sigXZ
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul, hz2, hx2]
      have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
          Real.cos_sq_add_sin_sq, Complex.ofReal_one]
      have hanti : ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • (weylPauli2 0 * weylPauli2 1) +
          ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • (weylPauli2 1 * weylPauli2 0) = 0 := by
        rw [mul_comm (Real.sin θ : ℂ) (Real.cos θ : ℂ), ← smul_add, hzx, smul_zero]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have ha := congrFun (congrFun hanti i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at ha
      linear_combination ha + (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * hcs
  have hUp2_u : ∀ θ φ : ℝ, (U_pauli2 θ φ)ᴴ * U_pauli2 θ φ = 1 ∧ U_pauli2 θ φ * (U_pauli2 θ φ)ᴴ = 1 := by
    intro θ φ
    have hL := hSigLaws θ
    have hEq : U_pauli2 θ φ = (Real.cos φ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((1 : ℂ) * Complex.I * (Real.sin φ : ℂ)) • sigXZ θ := by
      unfold U_pauli2; ext i j; simp
    rw [hEq]
    exact su2_axis_unitary (sigXZ θ) hL.1 hL.2 1 (by norm_num) (by norm_num) φ
  refine ⟨fun {_ _} _ _ _ _ ρ => hgen ρ, ⟨hWc_u, hUspin_u, fun ρ A16 => ?_⟩,
      ⟨hSing_props, hUp2_u, fun θ φ A => ?_⟩⟩
  · intro ρ_W
    have hW := (hgen ρ).2.2.1 A16 W_chiral_Fin4 hWc_u.1 hWc_u.2
    refine ⟨hW.1, hW.2, fun n hn θ => ?_⟩
    intro ρ_S
    have hS := (hgen ρ).2.2.1 A16 (U_spin4 n θ) (hUspin_u n hn θ).1 (hUspin_u n hn θ).2
    refine ⟨hS.1, hS.2, fun b => ?_, fun a => ?_, ?_⟩
    · exact ((hgen ρ).2.2.1 (T_su2 b) (U_spin4 n θ) (hUspin_u n hn θ).1 (hUspin_u n hn θ).2).2
    · exact ((hgen ρ).2.2.1 (L_su3 a) (U_spin4 n θ) (hUspin_u n hn θ).1 (hUspin_u n hn θ).2).2
    · exact ((hgen ρ).2.2.1 Y_diag16 (U_spin4 n θ) (hUspin_u n hn θ).1 (hUspin_u n hn θ).2).2
  · intro ρ'
    have hP := (hgen rhoSinglet).2.2.1 A (U_pauli2 θ φ) (hUp2_u θ φ).1 (hUp2_u θ φ).2
    refine ⟨hP.1.trans hSing_props.2.2.1, ?_⟩
    rw [hP.2, hSing_props.2.2.1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]


/-! ## Axiom check -/

#print axioms CleanCrystal_SternGerlach_E12Spin_And_E10_TimeDilation_VelocityAddition
#print axioms CleanCrystal_BipartiteNoSignalling_PartialTrace_E12AndQubit

end Reached.SternGerlachAndNoSignalling
