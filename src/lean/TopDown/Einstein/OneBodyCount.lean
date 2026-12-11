import TopDown.Einstein.FrameDragging

/-!
# The tensor count of one body (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-056
**Shows:**
- Formalises top-down statements including base_source, count4_eq, count_source, count_trace, count_divergence, count_split.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

set_option linter.unusedSimpArgs false

namespace TopDown.Einstein.OneBodyCount

open TopDown.Einstein.FrameDragging

variable {A : Type*} [CommRing A] (P : Space A)

/-- Kronecker's delta. -/
def dl (a b : Fin 3) : A := if a = b then 1 else 0

/-- The potential of one body, `U = M/r`. -/
def U (M : ℤ) : A := M • P.s

/-- Four times the tensor count of one body: `U²·(δ_ab − x_a·x_b/r²)`. -/
def count4 (M : ℤ) (a b : Fin 3) : A :=
  U P M ^ 2 * (dl a b - P.x a * P.x b * P.s ^ 2)

/-- Four times the relabelling: `M²·x_b/r²`. -/
def shift4 (M : ℤ) (b : Fin 3) : A := (M ^ 2) • (P.x b * P.s ^ 2)

/-- The case `M = 1`: the Laplacian of `(δ_ab − x_a·x_b/r²)/r²` is `4·∂ₐ(1/r)·∂_b(1/r)`. -/
theorem base_source (a b : Fin 3) :
    P.lap (P.s ^ 2 * (dl a b - P.x a * P.x b * P.s ^ 2)) = 4 * (P.D a P.s * P.D b P.s) := by
  have h := P.rs
  unfold Space.lap dl
  fin_cases a <;> fin_cases b <;>
  · simp only [map_add, map_sub, map_neg, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, P.Ds, P.Dx00, P.Dx11, P.Dx22, P.Dx01, P.Dx02, P.Dx10,
      P.Dx12, P.Dx20, P.Dx21, map_zero, Derivation.map_one_eq_zero, map_nsmul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
      Fin.reduceEq]
    simp only [nsmul_eq_mul]
    push_cast
    first
      | linear_combination (8 * P.s ^ 4 - 24 * P.x 0 ^ 2 * P.s ^ 6) * h
      | linear_combination (8 * P.s ^ 4 - 24 * P.x 1 ^ 2 * P.s ^ 6) * h
      | linear_combination (8 * P.s ^ 4 - 24 * P.x 2 ^ 2 * P.s ^ 6) * h
      | linear_combination (-24 * P.s ^ 6 * P.x 0 * P.x 1) * h
      | linear_combination (-24 * P.s ^ 6 * P.x 0 * P.x 2) * h
      | linear_combination (-24 * P.s ^ 6 * P.x 1 * P.x 2) * h

theorem count4_eq (M : ℤ) (a b : Fin 3) :
    count4 P M a b = (M ^ 2) • (P.s ^ 2 * (dl a b - P.x a * P.x b * P.s ^ 2)) := by
  unfold count4 U
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- **The tensor count of one body has the right source.** The Laplacian of
`U²·(δ_ab − x_a·x_b/r²)` is four times `∂ₐU·∂_bU`. -/
theorem count_source (M : ℤ) (a b : Fin 3) :
    P.lap (count4 P M a b) = 4 * (P.D a (U P M) * P.D b (U P M)) := by
  rw [count4_eq, Space.lap_zsmul, base_source]
  unfold U
  rw [map_zsmul, map_zsmul]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- **Its trace is `½U²`.** Four times the trace is `2U²`. -/
theorem count_trace (M : ℤ) :
    count4 P M 0 0 + count4 P M 1 1 + count4 P M 2 2 = 2 * U P M ^ 2 := by
  unfold count4 dl
  simp only [ite_true]
  linear_combination (-(U P M ^ 2)) * P.rs

/-- **Its divergence is `½·U·∂ₐU`.** Four times the divergence is `2·U·∂ₐU`. -/
theorem count_divergence (M : ℤ) (a : Fin 3) :
    P.D 0 (count4 P M a 0) + P.D 1 (count4 P M a 1) + P.D 2 (count4 P M a 2)
      = 2 * (U P M * P.D a (U P M)) := by
  have h := P.rs
  simp only [count4_eq]
  unfold U dl
  fin_cases a <;>
  · simp only [map_add, map_sub, map_neg, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, P.Ds, P.Dx00, P.Dx11, P.Dx22, P.Dx01, P.Dx02, P.Dx10,
      P.Dx12, P.Dx20, P.Dx21, map_zero, Derivation.map_one_eq_zero, map_nsmul, map_zsmul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
      Fin.reduceEq]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    first
      | linear_combination (4 * (M : A) ^ 2 * P.x 0 * P.s ^ 4) * h
      | linear_combination (4 * (M : A) ^ 2 * P.x 1 * P.s ^ 4) * h
      | linear_combination (4 * (M : A) ^ 2 * P.x 2 * P.s ^ 4) * h

/-- **The split.** Twice `U²·(δ_ab − n_a·n_b)` is `U²·δ_ab` plus `U²·(δ_ab − 2·n_a·n_b)`. -/
theorem count_split (M : ℤ) (a b : Fin 3) :
    2 * count4 P M a b
      = U P M ^ 2 * dl a b + U P M ^ 2 * (dl a b - 2 * (P.x a * P.x b * P.s ^ 2)) := by
  unfold count4
  ring

/-- **The second piece is a relabelling.** With `ξ = M²·x/(4r²)`, the sum `∂ₐξ_b + ∂_bξₐ` is
`½·U²·(δ_ab − 2·n_a·n_b)`. Here both sides are multiplied by four. -/
theorem count_relabelling (M : ℤ) (a b : Fin 3) :
    P.D a (shift4 P M b) + P.D b (shift4 P M a)
      = 2 * (U P M ^ 2 * (dl a b - 2 * (P.x a * P.x b * P.s ^ 2))) := by
  unfold shift4 U dl
  fin_cases a <;> fin_cases b <;>
  · simp only [map_add, map_sub, map_neg, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, P.Ds, P.Dx00, P.Dx11, P.Dx22, P.Dx01, P.Dx02, P.Dx10,
      P.Dx12, P.Dx20, P.Dx21, map_zero, Derivation.map_one_eq_zero, map_nsmul, map_zsmul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
      Fin.reduceEq]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

/-- **The tensor count of one body in one line.** Four times the count is half of `U²·δ_ab`
plus the relabelling by `ξ`: `8·χ_ab = U²·δ_ab + 4·(∂ₐξ_b + ∂_bξₐ)`, written with `4χ` and `4ξ`. -/
theorem count_is_trace_plus_relabelling (M : ℤ) (a b : Fin 3) :
    4 * count4 P M a b
      = 2 * (U P M ^ 2 * dl a b) + (P.D a (shift4 P M b) + P.D b (shift4 P M a)) := by
  rw [count_relabelling]
  unfold count4
  ring

end TopDown.Einstein.OneBodyCount
