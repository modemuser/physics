import Mathlib
import Physics.SpaceTime.FourNullLinks
import Physics.Tick.LinksAreAQuaternion
import Physics.SpaceTime.SpinNeedsADivisionAlgebra

/-!
# The Walk Is Forced by the Links (`TheWalkIsForcedByTheLinks`)

**Records:** CRY-1858
**Shows:**
- Proves the main results (linkGramQ_eq, J4Q_mul_J4Q, S4_eq_half_J4Q_sub_one, S4_transpose, S4_sq, permMatrix_apply_eq, permMatrix_mul_transpose, permMatrix_mul_J4Q) on the module's objects.
**Does not show:**
- Does not derive the choice of signs (`Lx, Ly, Lz`) uniquely among the `±` conventions without the orientation choice of `LinksAreAQuaternion`.
- Does not prove uniqueness of `O(3, 1)` or `Pin(3)` in continuous spacetime; proves the exact finite symmetry obstruction on `linkGramQ = 1 - J4` and its signed double cover `Q₈` on `V₄`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheWalkIsForcedByTheLinks

open Matrix
open Physics.SpaceTime.FourNullLinks (linkGram linkGram_eq)
open Physics.Tick.LinksAreAQuaternion (Lx Ly Lz S4 L_sq Lx_Ly Ly_Lz Lz_Lx S_comm_perm S_not_comm_Lx)
open Physics.SpaceTime.SpinNeedsADivisionAlgebra
  (HasAnticommutingComplexStructures hasAnticommuting_four)

/-- All-ones `4 × 4` matrix `J` over `ℚ`. -/
def J4Q : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun _ _ => 1

/-- Rational cast of `FourNullLinks.linkGram` (`1 - J`). -/
def linkGramQ : Matrix (Fin 4) (Fin 4) ℚ := linkGram.map (Int.castRingHom ℚ)

lemma linkGramQ_eq : linkGramQ = 1 - J4Q := by
  ext i j
  simp only [linkGramQ, Matrix.map_apply, linkGram_eq, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply, J4Q, eq_intCast]
  split_ifs <;> norm_num

lemma J4Q_mul_J4Q : J4Q * J4Q = (4 : ℚ) • J4Q := by
  ext i j
  simp [Matrix.mul_apply, J4Q]

lemma S4_eq_half_J4Q_sub_one : S4 = (1 / 2 : ℚ) • J4Q - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S4, J4Q, Physics.SpaceTime.MirrorLinks.S, Physics.SpaceTime.MirrorLinks.J4]

lemma S4_transpose : S4ᵀ = S4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S4, Physics.SpaceTime.MirrorLinks.S, Physics.SpaceTime.MirrorLinks.J4]

lemma S4_sq : S4 * S4 = 1 := by
  rw [S4_eq_half_J4Q_sub_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, J4Q_mul_J4Q]
  ext i j
  simp [J4Q]
  ring

lemma permMatrix_apply_eq (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (σ.permMatrix ℚ) i j = if σ i = j then 1 else 0 := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]

lemma permMatrix_mul_transpose (σ : Equiv.Perm (Fin 4)) :
    (σ.permMatrix ℚ)ᵀ * (σ.permMatrix ℚ) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix_apply_eq, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum : ∑ x : Fin 4, (if σ x = i then (1 : ℚ) else 0) * (if σ x = i then 1 else 0) =
        ∑ x : Fin 4, (if x = σ.symm i then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = σ.symm i
      · simp [hx]
      · have hs : σ x ≠ i := fun hh => hx (σ.symm_apply_eq.mpr hh.symm).symm
        simp [hx, hs]
    rw [hsum, Finset.sum_ite_eq']
    simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : σ x = i
    · simp [hx, hij]
    · simp [hx]

lemma permMatrix_mul_J4Q (σ : Equiv.Perm (Fin 4)) :
    (σ.permMatrix ℚ) * J4Q = J4Q := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix_apply_eq, J4Q, Matrix.of_apply, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma transpose_permMatrix_mul_J4Q (σ : Equiv.Perm (Fin 4)) :
    (σ.permMatrix ℚ)ᵀ * J4Q = J4Q := by
  have ht : (σ.permMatrix ℚ)ᵀ = Equiv.Perm.permMatrix ℚ σ.symm := by
    ext i j
    simp only [Matrix.transpose_apply, permMatrix_apply_eq]
    by_cases h : σ j = i
    · have hs : σ.symm i = j := σ.symm_apply_eq.mpr h.symm
      simp [h, hs]
    · have hs : σ.symm i ≠ j := fun hh => h (σ.symm_apply_eq.mp hh).symm
      simp [h, hs]
  rw [ht]
  exact permMatrix_mul_J4Q σ.symm

lemma J4Q_mul_permMatrix (σ : Equiv.Perm (Fin 4)) :
    J4Q * (σ.permMatrix ℚ) = J4Q := by
  have h := transpose_permMatrix_mul_J4Q σ
  have hT := congrArg Matrix.transpose h
  have hJT : J4Qᵀ = J4Q := by ext i j; rfl
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, hJT] at hT

/-- **Symmetry of `linkGramQ` (`1 - J`):**
every permutation `P_σ` (`σ ∈ S₄`) and the sum-reflection `S4 = (1/2) J4 - 1` preserve `linkGramQ`,
and `S4` commutes with every `P_σ` (`S4 * S4 = 1`). -/
theorem symmetries_preserve_linkGram :
    (∀ σ : Equiv.Perm (Fin 4),
      (σ.permMatrix ℚ)ᵀ * linkGramQ * (σ.permMatrix ℚ) = linkGramQ) ∧
    (S4ᵀ * linkGramQ * S4 = linkGramQ) ∧
    (S4 * S4 = 1) ∧
    (∀ σ : Equiv.Perm (Fin 4), S4 * (σ.permMatrix ℚ) = (σ.permMatrix ℚ) * S4) := by
  refine ⟨fun σ => ?_, ?_, S4_sq, S_comm_perm⟩
  · rw [linkGramQ_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      permMatrix_mul_transpose, transpose_permMatrix_mul_J4Q, J4Q_mul_permMatrix]
  · rw [S4_transpose, S4_eq_half_J4Q_sub_one, linkGramQ_eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, J4Q_mul_J4Q]
    ext i j
    simp [J4Q]
    ring

/-- **Exact obstruction:** NO element of `{P_σ, S4 * P_σ | σ ∈ S₄}` (`48` elements)
can square to `-1` (hence the link-Gram symmetries cannot supply even a single complex structure). -/
theorem no_link_symmetry_squares_to_neg_one (σ : Equiv.Perm (Fin 4)) :
    (σ.permMatrix ℚ) * (σ.permMatrix ℚ) ≠ -1 ∧
    (S4 * (σ.permMatrix ℚ)) * (S4 * (σ.permMatrix ℚ)) ≠ -1 := by
  have hP_nonneg : 0 ≤ ((σ.permMatrix ℚ) * (σ.permMatrix ℚ)).trace := by
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, permMatrix_apply_eq]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hneg_tr : (-1 : Matrix (Fin 4) (Fin 4) ℚ).trace = -4 := by
    simp [Matrix.trace]
  have h1 : (σ.permMatrix ℚ) * (σ.permMatrix ℚ) ≠ -1 := by
    intro h
    rw [h, hneg_tr] at hP_nonneg
    norm_num at hP_nonneg
  have h2 : (S4 * (σ.permMatrix ℚ)) * (S4 * (σ.permMatrix ℚ)) ≠ -1 := by
    have heq : (S4 * (σ.permMatrix ℚ)) * (S4 * (σ.permMatrix ℚ)) =
        (σ.permMatrix ℚ) * (σ.permMatrix ℚ) := by
      calc (S4 * (σ.permMatrix ℚ)) * (S4 * (σ.permMatrix ℚ))
          = S4 * ((σ.permMatrix ℚ) * S4) * (σ.permMatrix ℚ) := by simp [Matrix.mul_assoc]
        _ = S4 * (S4 * (σ.permMatrix ℚ)) * (σ.permMatrix ℚ) := by rw [S_comm_perm]
        _ = (S4 * S4) * ((σ.permMatrix ℚ) * (σ.permMatrix ℚ)) := by simp [Matrix.mul_assoc]
        _ = (σ.permMatrix ℚ) * (σ.permMatrix ℚ) := by rw [S4_sq, Matrix.one_mul]
    rw [heq]
    exact h1
  exact ⟨h1, h2⟩

/-! ## §2 The Klein four-group `V₄ ⊂ S₄` and its signed lifts `Lx, Ly, Lz` (`Q₈`) -/

def σx : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def σy : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
def σz : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

/-- The three nontrivial elements of `V₄ ⊂ S₄` are commuting fixed-point-free involutions. -/
theorem klein_four_in_S4 :
    (σx * σx = 1 ∧ σy * σy = 1 ∧ σz * σz = 1) ∧
    (σx * σy = σz ∧ σy * σx = σz ∧ σy * σz = σx ∧ σz * σy = σx ∧ σz * σx = σy ∧ σx * σz = σy) ∧
    (∀ i : Fin 4, σx i ≠ i ∧ σy i ≠ i ∧ σz i ≠ i) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun i => ?_⟩ <;>
    first | (ext i; fin_cases i <;> decide) | (fin_cases i <;> decide)

/-- `Lx, Ly, Lz` are signed lifts of `σx, σy, σz`, anticommute with square `-1`,
preserve Euclidean `1`, and break `linkGramQ` (`1 - J`). -/
theorem signed_lifts_force_quaternions_and_break_linkGram :
    -- (1) Entrywise signed lifts of V₄
    (∀ i j : Fin 4, |Lx i j| = (σx.permMatrix ℚ) i j ∧
      |Ly i j| = (σy.permMatrix ℚ) i j ∧
      |Lz i j| = (σz.permMatrix ℚ) i j) ∧
    -- (2) Quaternion relations (Q₈ double cover of V₄) and anticommuting complex structures on ℝ⁴
    (Lx * Lx = -1 ∧ Ly * Ly = -1 ∧ Lz * Lz = -1) ∧
    (Lx * Ly = -Ly * Lx ∧ Ly * Lz = -Lz * Ly ∧ Lz * Lx = -Lx * Lz) ∧
    HasAnticommutingComplexStructures 4 ∧
    -- (3) Preserve Euclidean I but break linkGramQ = 1 - J and fail to commute with S4
    (Lxᵀ * Lx = 1 ∧ Lyᵀ * Ly = 1 ∧ Lzᵀ * Lz = 1) ∧
    (Lxᵀ * linkGramQ * Lx ≠ linkGramQ ∧ Lyᵀ * linkGramQ * Ly ≠ linkGramQ ∧
      Lzᵀ * linkGramQ * Lz ≠ linkGramQ) ∧
    (S4 * Lx ≠ Lx * S4) := by
  have habs : ∀ i j : Fin 4, |Lx i j| = (σx.permMatrix ℚ) i j ∧
      |Ly i j| = (σy.permMatrix ℚ) i j ∧ |Lz i j| = (σz.permMatrix ℚ) i j := by
    intro i j
    simp only [permMatrix_apply_eq]
    fin_cases i <;> fin_cases j <;> simp [Lx, Ly, Lz, σx, σy, σz] <;> decide
  have hanti : Lx * Ly = -Ly * Lx ∧ Ly * Lz = -Lz * Ly ∧ Lz * Lx = -Lx * Lz := by
    have hxy : Lx * Ly = -Ly * Lx := by ext i j; fin_cases i <;> fin_cases j <;> simp [Lx, Ly]
    have hyz : Ly * Lz = -Lz * Ly := by ext i j; fin_cases i <;> fin_cases j <;> simp [Ly, Lz]
    have hzx : Lz * Lx = -Lx * Lz := by ext i j; fin_cases i <;> fin_cases j <;> simp [Lz, Lx]
    exact ⟨hxy, hyz, hzx⟩
  have hI : Lxᵀ * Lx = 1 ∧ Lyᵀ * Ly = 1 ∧ Lzᵀ * Lz = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Lx, Ly, Lz])
  have hbrx : Lxᵀ * linkGramQ * Lx ≠ linkGramQ := by
    intro h
    have h1 := congrFun (congrFun h 0) 1
    simp [linkGramQ_eq, Matrix.mul_apply, Matrix.transpose_apply, J4Q, Lx, Fin.sum_univ_four] at h1
    norm_num at h1
  have hbry : Lyᵀ * linkGramQ * Ly ≠ linkGramQ := by
    intro h
    have h1 := congrFun (congrFun h 0) 1
    simp [linkGramQ_eq, Matrix.mul_apply, Matrix.transpose_apply, J4Q, Ly, Fin.sum_univ_four] at h1
    norm_num at h1
  have hbrz : Lzᵀ * linkGramQ * Lz ≠ linkGramQ := by
    intro h
    have h1 := congrFun (congrFun h 0) 3
    simp [linkGramQ_eq, Matrix.mul_apply, Matrix.transpose_apply, J4Q, Lz, Fin.sum_univ_four] at h1
    norm_num at h1
  exact ⟨habs, L_sq, hanti, hasAnticommuting_four, hI, ⟨hbrx, hbry, hbrz⟩, S_not_comm_Lx⟩

end Physics.SpaceTime.TheWalkIsForcedByTheLinks

#print axioms Physics.SpaceTime.TheWalkIsForcedByTheLinks.symmetries_preserve_linkGram
#print axioms Physics.SpaceTime.TheWalkIsForcedByTheLinks.no_link_symmetry_squares_to_neg_one
#print axioms Physics.SpaceTime.TheWalkIsForcedByTheLinks.klein_four_in_S4
#print axioms Physics.SpaceTime.TheWalkIsForcedByTheLinks.signed_lifts_force_quaternions_and_break_linkGram
