import Mathlib
import TopDown.Bridge.SignedCounts

/-!
# No cloning of amounts by a linear step; copying wires, read as counts, does clone (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-133
**Shows:**
- Formalises top-down statements including inner_tens, no_cloning, no_cloning_unit, fanout_sc, fanout_length, fanout_additive.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.NoCloning

open scoped InnerProductSpace
open TopDown.Bridge.SignedCounts

/-! ## Part A: a linear step that keeps squares cannot copy two unlike amounts -/

section A
variable {ι : Type} [Fintype ι]

/-- The plain product of two amounts: `(x ⊗ y)(i,j) = x i * y j`. -/
noncomputable def tens (x y : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p => x p.1 * y p.2)

theorem inner_tens (x y x' y' : EuclideanSpace ℂ ι) :
    ⟪tens x y, tens x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ := by
  simp only [tens, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem no_cloning (U : EuclideanSpace ℂ (ι × ι) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × ι))
    (b ψ φ : EuclideanSpace ℂ ι) (hb : ⟪b, b⟫_ℂ = 1)
    (hψ : U (tens ψ b) = tens ψ ψ) (hφ : U (tens φ b) = tens φ φ) :
    ⟪ψ, φ⟫_ℂ = 0 ∨ ⟪ψ, φ⟫_ℂ = 1 := by
  have h := U.inner_map_map (tens ψ b) (tens φ b)
  rw [hψ, hφ, inner_tens, inner_tens, hb, mul_one] at h
  have h2 : ⟪ψ, φ⟫_ℂ * (⟪ψ, φ⟫_ℂ - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (sub_eq_zero.mp h3)

/-- **No cloning for unit amounts**: two amounts of square one that one such step copies are
equal or orthogonal. -/
theorem no_cloning_unit (U : EuclideanSpace ℂ (ι × ι) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × ι))
    (b ψ φ : EuclideanSpace ℂ ι) (hb : ⟪b, b⟫_ℂ = 1) (hψ1 : ‖ψ‖ = 1) (hφ1 : ‖φ‖ = 1)
    (hψ : U (tens ψ b) = tens ψ ψ) (hφ : U (tens φ b) = tens φ φ) :
    ψ = φ ∨ ⟪ψ, φ⟫_ℂ = 0 := by
  rcases no_cloning U b ψ φ hb hψ hφ with h | h
  · exact Or.inr h
  · left
    have hs := norm_sub_sq (𝕜 := ℂ) ψ φ
    rw [h, hψ1, hφ1] at hs
    simp at hs
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ψ - φ)]))

end A

/-! ## Part B: copying wires is a broadcast (a sum), cloning is a product -/

/-- Copying the wires of a bundle: the bundle laid beside itself. -/
def fanout (A : List Bool) : List Bool := A ++ A

/-- **Fan-out gives the SUM of the counts**: the count of the two copies together is twice
the count. -/
theorem fanout_sc (A : List Bool) : sc (fanout A) = sc A + sc A := by
  simp [fanout, sc_append]

theorem fanout_length (A : List Bool) : (fanout A).length = 2 * A.length := by
  simp [fanout]; ring

/-- **Fan-out is additive on joins**: the copies of a join have the sum of the copies' counts. -/
theorem fanout_additive (P Q : List Bool) :
    sc (fanout (P ++ Q)) = sc (fanout P) + sc (fanout Q) := by
  simp only [fanout_sc, sc_append]; ring

/-- **Fan-out does not keep the squares per wire**: the square of the count per wire of the
copies is twice that of `A` (the event of two counts over the root of the wires; a broadcast has
no root of two). Written without division:
`sc(copies)^2 * n = 2 * (sc(A)^2 * wires of copies)`. The missing factor is the `1/√2`. -/
theorem fanout_squares (A : List Bool) :
    (sc (fanout A)) ^ 2 * (A.length : ℤ) = 2 * ((sc A) ^ 2 * ((fanout A).length : ℤ)) := by
  rw [fanout_sc, fanout_length]; push_cast; ring

/-- **Cloning on amounts is the product**: a bundle met with its copy on the pair grid has the
square of the count (SignedCounts.grid_square). Sum and product agree only at 0 and 2. -/
theorem fanout_eq_clone_iff (A : List Bool) :
    sc (fanout A) = sc (grid xor A A) ↔ sc A = 0 ∨ sc A = 2 := by
  rw [fanout_sc, grid_square]
  constructor
  · intro h
    have : sc A * (sc A - 2) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- **The clone's count is not additive on joins**: for the join of two bundles of one wire
each, both nought, the clone of the join has count 4, the clones' counts add to 2. -/
theorem grid_not_additive :
    ∃ P Q : List Bool, sc (grid xor (P ++ Q) (P ++ Q)) ≠
      sc (grid xor P P) + sc (grid xor Q Q) := by
  refine ⟨[false], [false], ?_⟩
  simp only [grid_square, sc_append]
  simp [sc, TopDown.Floor.MeetingCount.sgn]

/-- **No additive step gives the clone's count**: no map `f` of counts that adds (`f (a + b) =
f a + f b`) has `f T = T^2` for every count `T` that a bundle can have. Fan-out is additive
(`fanout_additive`), the clone is not. -/
theorem no_additive_clone (f : ℤ → ℤ) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hclone : ∀ A : List Bool, f (sc A) = sc (grid xor A A)) : False := by
  have h1 := hclone [false]
  have h2 := hclone [false, false]
  have e1 : sc [false] = 1 := by simp [sc, TopDown.Floor.MeetingCount.sgn]
  have e2 : sc [false, false] = 2 := by simp [sc, TopDown.Floor.MeetingCount.sgn]
  rw [grid_square, e1] at h1
  rw [grid_square, e2] at h2
  have := hadd 1 1
  norm_num at h1 h2 this
  omega

end TopDown.Quantum.NoCloning
