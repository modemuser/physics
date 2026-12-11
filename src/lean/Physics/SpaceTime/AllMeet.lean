import Mathlib
import Physics.E8.Basic

/-!
# All Meet (`AllMeet`)

**Records:** CRY-1659
**Shows:**
- Proves the main results (sum norm gram K, gramK_eigenvectors, gramK4_diag, gramK5_diag, all_meet) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.AllMeet

open Matrix

/-- The `k × k` Gram matrix `3 I - J` for `k` unit-root vectors with pairwise product `-1`. -/
def gramK (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if i = j then 2 else -1

/-- All-ones vector of length `k`. -/
def onesVec (k : ℕ) : Fin k → ℤ := fun _ => 1

/-- Difference vector `e_0 - e_j` (`j : Fin k`) lying in `1^⊥`. -/
def diffVec {k : ℕ} (j : Fin k) : Fin k → ℤ :=
  fun i => (if i.1 = 0 then 1 else 0) - (if i = j then 1 else 0)

/-- Sum quadratic form `onesᵀ * G_k * ones = k * (3 - k)`. -/
lemma sum_norm_gramK (k : ℕ) :
    (onesVec k) ⬝ᵥ (gramK k *ᵥ onesVec k) = (k : ℤ) * (3 - (k : ℤ)) := by
  have hrow : ∀ i : Fin k, (gramK k *ᵥ onesVec k) i = 3 - (k : ℤ) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, gramK, onesVec, Matrix.of_apply, mul_one]
    have hsplit : (∑ j : Fin k, (if i = j then (2 : ℤ) else -1)) =
        (∑ j : Fin k, (if i = j then (3 : ℤ) else 0)) + ∑ _j : Fin k, (-1 : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij]
    rw [hsplit]
    have h1 : (∑ j : Fin k, (if i = j then (3 : ℤ) else 0)) = 3 := by
      simp [Finset.sum_ite_eq, Finset.mem_univ]
    have h2 : (∑ _j : Fin k, (-1 : ℤ)) = -(k : ℤ) := by
      simp [Finset.sum_const, Finset.card_fin]
    rw [h1, h2]; ring
  simp only [dotProduct, onesVec, one_mul, hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Eigenvector equations for `gramK k`:
    - `gramK k *ᵥ onesVec k = (3 - k) • onesVec k`;
    - `∑ i, diffVec j i = 0` and `gramK k *ᵥ diffVec j = 3 • diffVec j` for every `j : Fin k`. -/
lemma gramK_eigenvectors (k : ℕ) :
    (gramK k *ᵥ onesVec k = (3 - (k : ℤ)) • onesVec k) ∧
    (∀ v : Fin k → ℤ, (∑ i : Fin k, v i) = 0 → gramK k *ᵥ v = (3 : ℤ) • v) := by
  refine ⟨?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, gramK, onesVec, Matrix.of_apply, mul_one,
      Pi.smul_apply, smul_eq_mul]
    have hsplit : (∑ j : Fin k, (if i = j then (2 : ℤ) else -1)) =
        (∑ j : Fin k, (if i = j then (3 : ℤ) else 0)) + ∑ _j : Fin k, (-1 : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij]
    rw [hsplit, Finset.sum_ite_eq]
    simp [Finset.mem_univ]; ring
  · intro v hv
    ext i
    simp only [Matrix.mulVec, dotProduct, gramK, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : (∑ j : Fin k, (if i = j then (2 : ℤ) else -1) * v j) =
        (∑ j : Fin k, (if i = j then 3 * v j else 0)) - ∑ j : Fin k, v j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij] <;> ring
    rw [hsplit, Finset.sum_ite_eq]
    simp [Finset.mem_univ, hv]

/-- Explicit orthogonal basis of `ℤ^4` diagonalizing `gramK 4` to `diag(6, 2, 12, -4)` (`(3, 1)` signature):
    `b0 = (1, -1, 0, 0)`, `b1 = (1, 1, -2, 0)`, `b2 = (1, 1, 1, -3)`, `b3 = (1, 1, 1, 1)`. -/
private def diagBasis4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -1,  0,  0;
     1,  1, -2,  0;
     1,  1,  1, -3;
     1,  1,  1,  1]

private lemma gramK4_diag :
    diagBasis4 * gramK 4 * diagBasis4ᵀ = Matrix.diagonal ![6, 18, 36, -4] ∧
    diagBasis4.det = 24 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- Explicit orthogonal basis of `ℤ^5` diagonalizing `gramK 5` to `(+, +, +, +, -)` (`(4, 1)` signature). -/
private def diagBasis5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, -1,  0,  0,  0;
     1,  1, -2,  0,  0;
     1,  1,  1, -3,  0;
     1,  1,  1,  1, -4;
     1,  1,  1,  1,  1]

private lemma gramK5_diag :
    diagBasis5 * gramK 5 * diagBasis5ᵀ = Matrix.diagonal ![6, 18, 36, 60, -10] ∧
    diagBasis5.det = 120 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **Main theorem (`P4`, `CRY-1572`):**
    For `k` norm-`2` vectors with pairwise inner product `-1`:
    1. `gramK k` has eigenvalue `3 - k` on `onesVec k`, and eigenvalue `3` on every `v` with `∑ i, v i = 0`.
       (In particular `k - 1` independent basis vectors `diffVec ⟨j+1, _⟩` lie in `ker (sum)` for `k ≥ 1`.)
    2. `onesVec k ⬝ᵥ (gramK k *ᵥ onesVec k) = k * (3 - k)`, equal to `+2` (`k = 2`), `0` (`k = 3`),
       `-4` (`k = 4`), and `-10` (`k = 5`).
    3. `gramK 4` is cogredient (`det ≠ 0`) to `diag(6, 18, 36, -4)` (signature `(3, 1)`), and
       `gramK 5` is cogredient to `diag(6, 18, 36, 60, -10)` (signature `(4, 1)`). -/
theorem all_meet :
    (∀ k : ℕ, gramK k *ᵥ onesVec k = (3 - (k : ℤ)) • onesVec k) ∧
    (∀ (k : ℕ) (v : Fin k → ℤ), (∑ i : Fin k, v i) = 0 → gramK k *ᵥ v = (3 : ℤ) • v) ∧
    (∀ k : ℕ, (onesVec k) ⬝ᵥ (gramK k *ᵥ onesVec k) = (k : ℤ) * (3 - (k : ℤ))) ∧
    ((onesVec 2) ⬝ᵥ (gramK 2 *ᵥ onesVec 2) = 2 ∧
     (onesVec 3) ⬝ᵥ (gramK 3 *ᵥ onesVec 3) = 0 ∧
     (onesVec 4) ⬝ᵥ (gramK 4 *ᵥ onesVec 4) = -4 ∧
     (onesVec 5) ⬝ᵥ (gramK 5 *ᵥ onesVec 5) = -10) ∧
    (diagBasis4 * gramK 4 * diagBasis4ᵀ = Matrix.diagonal ![6, 18, 36, -4] ∧ diagBasis4.det ≠ 0) ∧
    (diagBasis5 * gramK 5 * diagBasis5ᵀ = Matrix.diagonal ![6, 18, 36, 60, -10] ∧ diagBasis5.det ≠ 0) := by
  refine ⟨fun k => (gramK_eigenvectors k).1, fun k => (gramK_eigenvectors k).2,
    sum_norm_gramK, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_norm_gramK]; norm_num
    · rw [sum_norm_gramK]; norm_num
    · rw [sum_norm_gramK]; norm_num
    · rw [sum_norm_gramK]; norm_num
  · exact ⟨gramK4_diag.1, by rw [gramK4_diag.2]; decide⟩
  · exact ⟨gramK5_diag.1, by rw [gramK5_diag.2]; decide⟩

end Physics.SpaceTime.AllMeet
