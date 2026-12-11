import TopDown.Horizon.SameFromOutside

/-!
# Same from outside, insides of different sizes (WAL-132, the box left open) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-132
**Shows:**
- `same_outside_partial_isometry`: for complex tables `M₁` (`r` rows, `n₁` columns) and `M₂` (`r` rows, `n₂` columns) with `M₁·M₁ᴴ = M₂·M₂ᴴ` there is an `n₁ × n₂` table `U` with `M₂ = M₁·U` and `U·Uᴴ·U = U` (a partial isometry). So insides that look the same from outside, of any sizes, differ by such a map.
- `partial_isometry_square_is_turn`: a square partial isometry that is invertible is a turn (`U·Uᴴ = 1`), so for equal sizes with `M₁` invertible this agrees with `SameFromOutside.same_outside_invertible`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.SameTablesIsometry

open Matrix

private theorem toE_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    toEuclideanLin (A * B) = toEuclideanLin A ∘ₗ toEuclideanLin B := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ A B

private theorem inner_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    inner ℂ (toEuclideanLin Mᴴ x) (toEuclideanLin Mᴴ x) =
      inner ℂ x (toEuclideanLin (M * Mᴴ) x) := by
  rw [toE_mul, LinearMap.comp_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

/-- **Insides of any sizes: the same from outside gives a partial isometry between them.** -/
theorem same_outside_partial_isometry {r n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin r) (Fin n₁) ℂ) (M₂ : Matrix (Fin r) (Fin n₂) ℂ)
    (h : M₁ * M₁ᴴ = M₂ * M₂ᴴ) :
    ∃ U : Matrix (Fin n₁) (Fin n₂) ℂ, M₂ = M₁ * U ∧ U * Uᴴ * U = U := by
  set A := toEuclideanLin M₁ᴴ
  set B := toEuclideanLin M₂ᴴ
  have hn : ∀ x, ‖B x‖ = ‖A x‖ := by
    intro x
    have e : inner ℂ (A x) (A x) = inner ℂ (B x) (B x) := by
      simp only [A, B, inner_adjoint, h]
    have e2 : ‖A x‖ ^ 2 = ‖B x‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, e]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e2).symm
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← norm_eq_zero, hn, hx, norm_zero]
  let q := (LinearMap.ker A).liftQ B hker
  let e := A.quotKerEquivRange
  let L₀ : LinearMap.range A →ₗ[ℂ] EuclideanSpace ℂ (Fin n₂) := q ∘ₗ e.symm.toLinearMap
  have hL₀ : ∀ x, L₀ ⟨A x, LinearMap.mem_range_self A x⟩ = B x := by
    intro x
    have : e.symm ⟨A x, LinearMap.mem_range_self A x⟩ = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe, this, q,
      Submodule.liftQ_apply]
  let L : LinearMap.range A →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n₂) :=
    { toLinearMap := L₀
      norm_map' := by
        rintro ⟨s, x, rfl⟩
        rw [hL₀, hn]
        rfl }
  -- the partial isometry: project onto the range of `A`, then apply `L`
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n₁)) := LinearMap.range A
  let P : EuclideanSpace ℂ (Fin n₁) →L[ℂ] EuclideanSpace ℂ (Fin n₁) := K.starProjection
  let W : EuclideanSpace ℂ (Fin n₁) →ₗ[ℂ] EuclideanSpace ℂ (Fin n₂) :=
    L.toLinearMap ∘ₗ (K.orthogonalProjectionOnto : _ →ₗ[ℂ] K)
  have hWx : ∀ x, W x = L (K.orthogonalProjectionOnto x) := fun x => rfl
  have hcoe : ∀ x, (K.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin n₁)) = P x := fun x => rfl
  have hWA : ∀ x, W (A x) = B x := by
    intro x
    have hm : A x ∈ K := LinearMap.mem_range_self A x
    have : K.orthogonalProjectionOnto (A x) = ⟨A x, hm⟩ := by
      apply Subtype.ext
      rw [hcoe]
      exact Submodule.starProjection_eq_self_iff.mpr hm
    rw [hWx, this]
    exact hL₀ x
  have hWinner : ∀ x y, inner ℂ (W x) (W y) = inner ℂ (P x) (P y) := by
    intro x y
    have hWn : ∀ z, ‖W z‖ = ‖P z‖ := by
      intro z
      rw [hWx]
      exact L.norm_map _
    rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (W x) (W y),
      inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (P x) (P y)]
    have e1 : ‖W x + W y‖ = ‖P x + P y‖ := by rw [← map_add, hWn, map_add]
    have e2 : ‖W x - W y‖ = ‖P x - P y‖ := by rw [← map_sub, hWn, map_sub]
    have e3 : ‖W x - (RCLike.I : ℂ) • W y‖ = ‖P x - (RCLike.I : ℂ) • P y‖ := by
      rw [← map_smul, ← map_sub, hWn, map_sub, map_smul]
    have e4 : ‖W x + (RCLike.I : ℂ) • W y‖ = ‖P x + (RCLike.I : ℂ) • P y‖ := by
      rw [← map_smul, ← map_add, hWn, map_add, map_smul]
    rw [e1, e2, e3, e4]
  have hPP : ∀ x y, inner ℂ (P x) (P y) = inner ℂ x (P y) := by
    intro x y
    rw [Submodule.inner_starProjection_left_eq_right]
    have : P (P y) = P y := by
      exact Submodule.starProjection_eq_self_iff.mpr (by
        have := Submodule.starProjection_apply K y
        exact (K.orthogonalProjectionOnto y).2)
    rw [this]
  have hWP : ∀ x, W (P x) = W x := by
    intro x
    rw [hWx, hWx]
    congr 1
    apply Subtype.ext
    rw [hcoe, hcoe]
    exact Submodule.starProjection_eq_self_iff.mpr (K.orthogonalProjectionOnto x).2
  -- `W† W = P`
  have hAdj : LinearMap.adjoint W ∘ₗ W = (P : _ →ₗ[ℂ] _) := by
    ext1 x
    apply ext_inner_right ℂ
    intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hWinner, hPP]
    exact (Submodule.inner_starProjection_left_eq_right K x y).symm
  have hWWW : W ∘ₗ LinearMap.adjoint W ∘ₗ W = W := by
    ext1 x
    have := congrArg (fun T => W (T x)) hAdj
    simp only [LinearMap.comp_apply] at this ⊢
    rw [this]
    exact hWP x
  let V : Matrix (Fin n₂) (Fin n₁) ℂ :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin n₂) (n := Fin n₁)).symm W
  have hV : toEuclideanLin V = W := by simp [V]
  have hVM : V * M₁ᴴ = M₂ᴴ := by
    apply toEuclideanLin.injective
    rw [toE_mul, hV]
    ext1 x
    exact hWA x
  refine ⟨Vᴴ, ?_, ?_⟩
  · have := congrArg Matrix.conjTranspose hVM
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at this
    exact this.symm
  · rw [Matrix.conjTranspose_conjTranspose]
    have : Vᴴ * V * Vᴴ = (V * Vᴴ * V)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [this]
    congr 1
    apply toEuclideanLin.injective
    rw [toE_mul, toE_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hV]
    exact hWWW

/-- **The case of equal sizes, recovered**: a full turn is not needed to say the map exists;
and when `U` is also onto (square, invertible), it is a turn. -/
theorem partial_isometry_square_is_turn {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * Uᴴ * U = U) (hinv : IsUnit U.det) : U * Uᴴ = 1 := by
  have h := hU
  obtain ⟨V, hV⟩ := (Matrix.isUnit_iff_isUnit_det U).mpr hinv |>.exists_right_inv
  calc U * Uᴴ = U * Uᴴ * (U * V) := by rw [hV, Matrix.mul_one]
    _ = (U * Uᴴ * U) * V := by simp only [Matrix.mul_assoc]
    _ = U * V := by rw [h]
    _ = 1 := hV

end TopDown.Horizon.SameTablesIsometry
