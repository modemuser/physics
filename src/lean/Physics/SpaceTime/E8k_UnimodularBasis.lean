import Mathlib
import Physics.E8.Basic

/-!
# Unimodular split basis for E16

**Records:** CRY-1064
**Shows:**
- `C16_symm`, `Gsplit16_symm`: both `16 × 16` Gram matrices are symmetric.
- `B16_mul_inv`, `B16inv_mul`: `B16 * B16inv = 1` and `B16inv * B16 = 1` over `ℤ`.
- `B16_lower_tri`, `B16_det`: `B16` is lower-triangular with diagonal `(1,..,1, -1,.., -1)` (`8` ones and `8` minus ones), hence `B16.det = 1` (`(-1)^8 = 1`).
- `B16_gram_eq`: `B16 * C16 * B16ᵀ = Gsplit16` entry by entry (`16 × 16`), proving `E16 = E8 ⊕ L_8` orthogonally as an exact unimodular isomorphism (index `1`, no glue).
**Does not show:**
- Bourbaki `E8` Cartan matrix (`E8`) and the `E16` Dynkin extension `C16`.
- The `k = 4` (`E12`) unimodular basis (`CRY-982`, cited).
- The complement of the tail `A_8` inside `E16` (index `2` over `E7 + Z u_8`, `run 1848` / `CRY-1029`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.E8k_UnimodularBasis

set_option maxHeartbeats 1000000

open Matrix

/-- Bourbaki `E8` Cartan matrix (`8 × 8` over `ℤ`). -/
def E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

/-- `E16` Cartan matrix: Bourbaki `E8` on indices `0..7`, with node `8` joined to `7`
and path `8 - 9 - 10 - 11 - 12 - 13 - 14 - 15` (same as `sims/run1848/run.py`). -/
def C16 : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then E8 ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else if i.1 = 7 ∧ j.1 = 8 then -1 else 0
    else
      if j.1 < 8 then (if i.1 = 8 ∧ j.1 = 7 then -1 else 0)
      else if i = j then 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
      else 0

/-- Split-basis Gram `Gsplit16 = diag(E8, 1 - J_8)` on `(e_1..e_8, n_1..n_8)`. -/
def Gsplit16 : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if hj : j.1 < 8 then E8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < 8 then 0 else if i = j then 0 else -1

/-- Highest root `θ = (2, 3, 4, 6, 5, 4, 3, 2)` of `E8`. -/
def theta : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- Integer change-of-basis matrix `B16` whose rows are `e_1..e_8` and
`n_j = -(θ + α_9 + ... + α_{8+j})` (`j = 1..8`) in the simple-root basis of `E16`. -/
def B16 : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if i = j then 1 else 0
    else
      if hj : j.1 < 8 then -theta ⟨j.1, hj⟩
      else if j.1 ≤ i.1 then -1 else 0

/-- Explicit integer inverse `B16inv` whose rows express `e_1..e_8`,
`α_9 = -θ - n_1`, and `α_{8+j} = n_{j-1} - n_j` (`j = 2..8`) in the split basis. -/
def B16inv : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 8 then
      if i = j then 1 else 0
    else if i.1 = 8 then
      if hj : j.1 < 8 then -theta ⟨j.1, hj⟩
      else if j.1 = 8 then -1 else 0
    else
      if j.1 + 1 = i.1 then 1
      else if j.1 = i.1 then -1 else 0

theorem C16_symm : C16ᵀ = C16 := by decide +kernel
theorem Gsplit16_symm : Gsplit16ᵀ = Gsplit16 := by decide +kernel

theorem B16_mul_inv : B16 * B16inv = 1 := by decide +kernel
theorem B16inv_mul : B16inv * B16 = 1 := by decide +kernel

theorem B16_lower_tri : B16.IsLowerTriangular := by
  intro i j hij
  have hij' : i.1 < j.1 := hij
  unfold B16
  simp only [Matrix.of_apply]
  by_cases hi : i.1 < 8
  · have hne : i ≠ j := Fin.ne_of_lt hij'
    simp [hi, hne]
  · have hnj : ¬ j.1 < 8 := by omega
    have hle : ¬ j.1 ≤ i.1 := by omega
    simp [hi, hnj, hle]

theorem B16_det : B16.det = 1 := by
  rw [Matrix.det_of_lowerTriangular B16 B16_lower_tri]
  decide +kernel

theorem B16_gram_eq : B16 * C16 * B16ᵀ = Gsplit16 := by
  decide +kernel

/-- Local `E8` Cartan matrix coincides with `Physics.E8.Basic.E8`. -/
theorem E8_eq_basic : E8 = Physics.E8.Basic.E8 := by
  decide

/-- Local highest root `theta` coincides with `Physics.E8.Basic.θ`. -/
theorem theta_eq_basic : theta = Physics.E8.Basic.θ := by
  decide

/-- Local `theta` is an E8 root in `Physics.E8.Basic`. -/
theorem theta_isRoot_basic : Physics.E8.Basic.IsRoot Physics.E8.Basic.E8 theta := by
  rw [theta_eq_basic]
  exact Physics.E8.Basic.θ_isRoot

#print axioms C16_symm
#print axioms Gsplit16_symm
#print axioms B16_mul_inv
#print axioms B16inv_mul
#print axioms B16_lower_tri
#print axioms B16_det
#print axioms B16_gram_eq

end Physics.SpaceTime.E8k_UnimodularBasis
