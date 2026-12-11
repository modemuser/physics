import Mathlib
import Physics.E8.Basic

/-!
# The helix of the three families: three family steps advance by `N θ = ω₆`

**Records:** CRY-679
**Shows:**
- Conventions (copied from `model/e8.py` and `sims/run1694/lib94.py`).
- Node numbers `1 … 8` are the model's (Bourbaki): edges `1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8`; index `j : Fin 8` is node `j + 1`. `C` is the E8 Cartan matrix in that numbering.
- A vector is its coefficients on the eight simple roots; the form is `⟨x, y⟩ = xᵀ C y`.
- `mirror i` is the matrix of `x ↦ x - ⟨x, α_i⟩ α_i` (row `i` of `1 - C`); `A78 = mirror 8 * mirror 7` (the mirror of node 7 FIRST, then node 8, as `word_perm_matrix([7,8])` in the code); the family cycle is `P = A78 * A78`.
- `copy` of a root is the triple of its coefficients on nodes `6, 7, 8`: copy 1 = `(1,0,0)`, copy 2 = `(1,1,0)`, copy 3 = `(1,1,1)`, copy 4 = `(-3,-2,-1)`; `P` carries 1 to 2 to 3 to 1.
**Does not show:**
- The affine Weyl group is not built; `T` is the simple map `x ↦ P x + θ` on `ℤ⁸`, the stack level statement `(t_θ P)³ = shift by ω₆` (with the closing node, run 1694 `f.py`) is not reproduced here.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.FamilyHelix

open Matrix

/-- The E8 Cartan matrix in the tower's numbering (index `j` is node `j + 1`), shared from `Physics.E8.Basic.E8`. -/
def C : Matrix (Fin 8) (Fin 8) ℤ := Physics.E8.Basic.E8

/-- The form `⟨x, y⟩ = xᵀ C y`. -/
def pair (x y : Fin 8 → ℤ) : ℤ := x ⬝ᵥ (C *ᵥ y)

/-- The mirror of node `i` (as a matrix on root coordinates): `x ↦ x - ⟨x, α_i⟩ α_i`. -/
def mirror (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  1 - Matrix.of fun a b => if a = i then C i b else 0

theorem mirror_eq_reflMat (i : Fin 8) :
    mirror i = Physics.E8.Basic.reflMat Physics.E8.Basic.E8 i := rfl

/-- The mirror of node 7, then node 8. -/
def A78 : Matrix (Fin 8) (Fin 8) ℤ := mirror 7 * mirror 6

/-- The family cycle. -/
def P : Matrix (Fin 8) (Fin 8) ℤ := A78 * A78

/-- The top root, shared from `Physics.E8.Basic.θ`. -/
def theta : Fin 8 → ℤ := Physics.E8.Basic.θ

/-- `N θ = θ + Pθ + P²θ`. -/
def Ntheta : Fin 8 → ℤ := theta + P *ᵥ theta + P *ᵥ (P *ᵥ theta)

theorem mirror_formula (i : Fin 8) (x : Fin 8 → ℤ) :
    mirror i *ᵥ x = x - (pair (Pi.single i 1) x) • Pi.single i 1 := by
  funext a
  simp only [mirror, pair, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Pi.single_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero]
  by_cases h : a = i
  · subst h; simp
  · simp [h]

theorem P_eq : P = !![
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 0, -1;
    0, 0, 0, 0, 0, 0, 1, -1] := by
  decide +kernel

/-- The family cycle has order three. -/
theorem P_cube : P * P * P = 1 := by
  decide +kernel

theorem theta_norm : pair theta theta = 2 := by
  decide +kernel

theorem Ntheta_eq : Ntheta = ![6, 9, 12, 18, 15, 12, 8, 4] := by
  decide +kernel

/-- `N θ` pairs to `δ_{i,6}` with every simple root. -/
theorem pair_Ntheta (i : Fin 8) : pair (Pi.single i 1) Ntheta = if i = 5 then 1 else 0 := by
  revert i
  decide +kernel

/-- `N θ` is the fundamental weight `ω₆`: the vector with `⟨α_i, v⟩ = δ_{i,6}`. -/
theorem Ntheta_is_omega6 : C *ᵥ Ntheta = Pi.single 5 1 := by
  decide +kernel

/-- Three family steps, lifted by the shift `θ`, advance by `N θ`. -/
theorem affine_cube (x : Fin 8 → ℤ) :
    let T : (Fin 8 → ℤ) → (Fin 8 → ℤ) := fun y => P *ᵥ y + theta
    T (T (T x)) = x + Ntheta := by
  intro T
  have h3 : P *ᵥ (P *ᵥ (P *ᵥ x)) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, P_cube, Matrix.one_mulVec]
  simp only [T, Ntheta, Matrix.mulVec_add, h3]
  abel

/-- The pitch of a root: its pairing with `N θ` is its coefficient on node 6. -/
theorem pitch_eq (x : Fin 8 → ℤ) : pair x Ntheta = x 5 := by
  have h := Ntheta_is_omega6
  simp [pair, h, dotProduct, Pi.single_apply]

/-- Copy 1, 2, 3 representatives (members `0,0,0,0,0,1,*,*` etc.): pitch `+1`. -/
theorem pitch_copy1 : pair ![0,0,0,0,0,1,0,0] Ntheta = 1 := by decide +kernel
theorem pitch_copy2 : pair ![0,0,0,0,0,1,1,0] Ntheta = 1 := by decide +kernel
theorem pitch_copy3 : pair ![0,0,0,0,0,1,1,1] Ntheta = 1 := by decide +kernel
/-- Other members of copies 1, 2, 3 (nodes 4, 5 added). -/
theorem pitch_copies_other :
    pair ![0,0,0,1,1,1,0,0] Ntheta = 1 ∧ pair ![0,0,0,1,1,1,1,0] Ntheta = 1 ∧
    pair ![0,0,0,1,1,1,1,1] Ntheta = 1 := by decide +kernel
/-- A mirror (antimatter): `-1`. -/
theorem pitch_mirror : pair ![0,0,0,0,0,-1,-1,-1] Ntheta = -1 := by decide +kernel
/-- Copy 4: `-3`. -/
theorem pitch_copy4 : pair ![-2,-3,-4,-6,-5,-3,-2,-1] Ntheta = -3 := by decide +kernel
/-- Force roots (node 1, node 5; coefficient on node 6 is zero): `0`. -/
theorem pitch_force : pair ![1,0,0,0,0,0,0,0] Ntheta = 0 ∧ pair ![0,0,0,0,1,0,0,0] Ntheta = 0 := by
  decide +kernel

/-- `P` carries copy 1 to copy 2 on the representative root. -/
theorem P_copy12 : P *ᵥ ![0,0,0,0,0,1,0,0] = ![0,0,0,0,0,1,1,0] := by decide +kernel

/-- `N α_i` for a simple root as the shift `β = α_i` (table only): `N α_7 = N α_8 = 0` (pitch zero, they are
the family plane itself), and for `i ≠ 7, 8` the vector `N α_i` is not a multiple of `ω₆` (some pairing with a
simple root other than `α_6` is nonzero), so no simple root gives the helix; the helix needs `β = θ`. -/
theorem beta_table (i : Fin 8) :
    (C *ᵥ (Pi.single i 1 + P *ᵥ Pi.single i 1 + P *ᵥ (P *ᵥ Pi.single i 1)) = 0 ↔ i = 6 ∨ i = 7) ∧
    (i ≠ 6 → i ≠ 7 → ∃ j : Fin 8, j ≠ 5 ∧
      (C *ᵥ (Pi.single i 1 + P *ᵥ Pi.single i 1 + P *ᵥ (P *ᵥ Pi.single i 1))) j ≠ 0) := by
  revert i
  decide +kernel

end Physics.Particles.FamilyHelix
