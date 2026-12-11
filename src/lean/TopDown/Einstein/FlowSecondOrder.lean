import TopDown.Einstein.OneBodyCount

/-!
# The flow of one body at second order in its mass (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-081
**Shows:**
- Formalises top-down statements including lap_mul, lap_U, lap_U_sq, g_sq, rest_curl_form, moving_first_order.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

set_option linter.unusedSimpArgs false

namespace TopDown.Einstein.FlowSecondOrder

open TopDown.Einstein.FrameDragging TopDown.Einstein.OneBodyCount

variable {A : Type*} [CommRing A] (P : Space A)

/-- The slope of the field of one body, `g_j = ∂_j U`. -/
def g (M : ℤ) (j : Fin 3) : A := P.D j (U P M)

/-- The terms of the rule that hold one slope and one derivative of the flow, times four:
`g_j·∂_j G_i + 14·g_j·∂_i G_j − 14·g_i·∂_j G_j`. -/
def rest (M : ℤ) (G : Fin 3 → A) (i : Fin 3) : A :=
  (g P M 0 * P.D 0 (G i) + g P M 1 * P.D 1 (G i) + g P M 2 * P.D 2 (G i))
    + 14 * (g P M 0 * P.D i (G 0) + g P M 1 * P.D i (G 1) + g P M 2 * P.D i (G 2))
    - 14 * g P M i * (P.D 0 (G 0) + P.D 1 (G 1) + P.D 2 (G 2))

/-- The link weight alone, with a whole number `c` for four times the weight:
`c·g_j·∂_j G_i`. -/
def link (M : ℤ) (c : ℤ) (G : Fin 3 → A) (i : Fin 3) : A :=
  c • (g P M 0 * P.D 0 (G i) + g P M 1 * P.D 1 (G i) + g P M 2 * P.D 2 (G i))

/-- The Laplacian of a product. -/
theorem lap_mul (f h : A) :
    P.lap (f * h) = P.lap f * h
      + 2 * (P.D 0 f * P.D 0 h + P.D 1 f * P.D 1 h + P.D 2 f * P.D 2 h) + f * P.lap h := by
  unfold Space.lap
  simp only [Derivation.leibniz, map_add, smul_eq_mul]
  ring

/-- The field of one body is harmonic. -/
theorem lap_U (M : ℤ) : P.lap (U P M) = 0 := by
  unfold U
  rw [Space.lap_zsmul, P.lap_s, smul_zero]

/-- The Laplacian of `U²` is twice the slope squared. -/
theorem lap_U_sq (M : ℤ) :
    P.lap (U P M ^ 2) = 2 * (g P M 0 ^ 2 + g P M 1 ^ 2 + g P M 2 ^ 2) := by
  rw [pow_two, lap_mul, lap_U]
  unfold g
  ring

/-- The slope squared of one body is `M²·s⁴`. -/
theorem g_sq (M : ℤ) : g P M 0 ^ 2 + g P M 1 ^ 2 + g P M 2 ^ 2 = (M : A) ^ 2 * P.s ^ 4 := by
  unfold g U
  simp only [map_zsmul, P.Ds]
  simp only [zsmul_eq_mul]
  linear_combination ((M : A) ^ 2 * P.s ^ 4) * P.rs

/-- **The same rule written with a curl.** With `a = g_j·∂_j G_i` and `b = g_j·∂_i G_j`, so that
`b − a` is the part `i` of the slope crossed with the curl of `G`: `15·a + 14·(b − a)` is
`a + 14·b`. So `¼(g·∇)G + (7/2)·g_j·∂_i G_j` is `(15/4)(g·∇)G + (7/2)·g × curl G`. -/
theorem rest_curl_form (M : ℤ) (G : Fin 3 → A) (i : Fin 3) :
    15 * (g P M 0 * P.D 0 (G i) + g P M 1 * P.D 1 (G i) + g P M 2 * P.D 2 (G i))
      + 14 * (g P M 0 * (P.D i (G 0) - P.D 0 (G i)) + g P M 1 * (P.D i (G 1) - P.D 1 (G i))
        + g P M 2 * (P.D i (G 2) - P.D 2 (G i)))
      - 14 * g P M i * (P.D 0 (G 0) + P.D 1 (G 1) + P.D 2 (G 2))
      = rest P M G i := by
  unfold rest
  ring

/-! ## A body in steady motion -/

/-- The first-order flow of a body in steady motion, `G1_i = −4·U·V_i`. -/
def moving1 (M : ℤ) (V : Fin 3 → ℤ) (i : Fin 3) : A := (-4 * V i) • U P M

/-- Twice the second-order flow of a body in steady motion, `2·G2_i = U²·V_i`. -/
def moving2x2 (M : ℤ) (V : Fin 3 → ℤ) (i : Fin 3) : A := V i • U P M ^ 2

/-- **The moving body at first order.** Each part of `−4·U·V` is harmonic. -/
theorem moving_first_order (M : ℤ) (V : Fin 3 → ℤ) (i : Fin 3) :
    P.lap (moving1 P M V i) = 0 := by
  unfold moving1
  rw [Space.lap_zsmul, lap_U, smul_zero]

/-- **The moving body at second order.** With `G1 = −4·U·V` and `2·G2 = U²·V`, the second-order
part of the rule is zero: `2·∇²(U²·V_i) + rest(G1)_i = 0`. This is `4·∇²G2_i + rest(G1)_i`. -/
theorem moving_second_order (M : ℤ) (V : Fin 3 → ℤ) (i : Fin 3) :
    2 * P.lap (moving2x2 P M V i) + rest P M (moving1 P M V) i = 0 := by
  unfold moving2x2 rest moving1
  rw [Space.lap_zsmul, lap_U_sq]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul]
  unfold g
  push_cast
  ring

/-- **The moving body with the link weight `2`.** If the weight were `2` in place of `¼`
(so `8` after the factor four) and nothing else, the moving body would leave `−28·|g|²·V_i`. -/
theorem moving_link_weight_two (M : ℤ) (V : Fin 3 → ℤ) (i : Fin 3) :
    2 * P.lap (moving2x2 P M V i) + link P M 8 (moving1 P M V) i
      = -28 * ((V i : A) * (g P M 0 ^ 2 + g P M 1 ^ 2 + g P M 2 ^ 2)) := by
  unfold moving2x2 link moving1
  rw [Space.lap_zsmul, lap_U_sq]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul]
  unfold g
  push_cast
  ring

/-- The same with the slope squared written out: the moving body would leave
`−28·M²·s⁴·V_i`. -/
theorem moving_link_weight_two' (M : ℤ) (V : Fin 3 → ℤ) (i : Fin 3) :
    2 * P.lap (moving2x2 P M V i) + link P M 8 (moving1 P M V) i
      = -28 * ((V i : A) * ((M : A) ^ 2 * P.s ^ 4)) := by
  rw [moving_link_weight_two, g_sq]

/-- The moving body with the link weight `¼` alone already solves the rule: the two terms with
`7/2` cancel each other for this field. -/
theorem moving_link_weight_quarter (M : ℤ) (V : Fin 3 → ℤ) (i : Fin 3) :
    2 * P.lap (moving2x2 P M V i) + link P M 1 (moving1 P M V) i = 0 := by
  unfold moving2x2 link moving1
  rw [Space.lap_zsmul, lap_U_sq]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul]
  unfold g
  push_cast
  ring

/-! ## A body turning about the third axis -/

/-- The field `K = (−x₁, x₀, 0)·s³`, the third axis crossed with `x`, over `r³`. -/
def K (i : Fin 3) : A := ![-(P.x 1 * P.s ^ 3), P.x 0 * P.s ^ 3, 0] i

/-- The first-order flow of a turning body, `G1 = −2·K`. -/
def turning1 (i : Fin 3) : A := (-2 : ℤ) • K P i

/-- The second-order flow of a turning body, `G2 = 2·U·K`. -/
def turning2 (M : ℤ) (i : Fin 3) : A := 2 * (U P M * K P i)

/-- The table of a turn about the third axis. -/
def axis3 : Fin 3 → Fin 3 → ℤ := ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- `K` is the flow `FrameDragging.flow` of the table `axis3`. -/
theorem K_eq_flow (i : Fin 3) : K P i = P.flow axis3 i := by
  unfold K Space.flow axis3
  fin_cases i <;> simp

/-- **The turning body at first order.** Each part of `K` is harmonic. -/
theorem turning_first_order (i : Fin 3) : P.lap (K P i) = 0 := by
  rw [K_eq_flow, P.flow_harmonic]

/-- **`K` has no divergence.** -/
theorem turning_div : P.D 0 (K P 0) + P.D 1 (K P 1) + P.D 2 (K P 2) = 0 := by
  simp only [K_eq_flow]
  exact P.flow_div axis3 (by decide)

/-- The slope along the gradient of `K`: `g_j·∂_j K_i = 2·M·s³·K_i`. -/
theorem slope_grad_K (M : ℤ) (i : Fin 3) :
    g P M 0 * P.D 0 (K P i) + g P M 1 * P.D 1 (K P i) + g P M 2 * P.D 2 (K P i)
      = 2 * (M : A) * P.s ^ 3 * K P i := by
  have h := P.rs
  unfold g U K
  fin_cases i <;>
  · simp only [map_add, map_sub, map_neg, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, P.Ds, P.Dx00, P.Dx11, P.Dx22, P.Dx01, P.Dx02, P.Dx10,
      P.Dx12, P.Dx20, P.Dx21, map_zero, Derivation.map_one_eq_zero, map_nsmul, map_zsmul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    first
      | linear_combination (-3 * (M : A) * P.x 1 * P.s ^ 6) * h
      | linear_combination (3 * (M : A) * P.x 0 * P.s ^ 6) * h
      | ring1

/-- The slope into the transposed gradient of `K`: `g_j·∂_i K_j = M·s³·K_i`. -/
theorem slope_grad_K_transposed (M : ℤ) (i : Fin 3) :
    g P M 0 * P.D i (K P 0) + g P M 1 * P.D i (K P 1) + g P M 2 * P.D i (K P 2)
      = (M : A) * P.s ^ 3 * K P i := by
  unfold g U K
  fin_cases i <;>
  · simp only [map_add, map_sub, map_neg, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, P.Ds, P.Dx00, P.Dx11, P.Dx22, P.Dx01, P.Dx02, P.Dx10,
      P.Dx12, P.Dx20, P.Dx21, map_zero, Derivation.map_one_eq_zero, map_nsmul, map_zsmul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring

/-- The Laplacian of `U·K_i` is `4·M·s³·K_i`. -/
theorem lap_U_K (M : ℤ) (i : Fin 3) :
    P.lap (U P M * K P i) = 4 * (M : A) * P.s ^ 3 * K P i := by
  have h := slope_grad_K P M i
  unfold g at h
  rw [lap_mul, lap_U, turning_first_order]
  linear_combination 2 * h

/-- **The turning body at second order.** With `G1 = −2·K` and `G2 = 2·U·K`, the second-order
part of the rule is zero: `4·∇²(2·U·K_i) + rest(G1)_i = 0`. -/
theorem turning_second_order (M : ℤ) (i : Fin 3) :
    4 * P.lap (turning2 P M i) + rest P M (turning1 P) i = 0 := by
  have h1 := slope_grad_K P M i
  have h2 := slope_grad_K_transposed P M i
  have h3 := turning_div P
  have h4 := lap_U_K P M i
  unfold turning2 rest turning1
  have e : P.lap (2 * (U P M * K P i)) = 2 * P.lap (U P M * K P i) := by
    have := Space.lap_int_mul P 2 (U P M * K P i)
    simpa using this
  rw [e]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul]
  push_cast
  linear_combination 8 * h4 - 2 * h1 - 28 * h2 + 28 * g P M i * h3

/-- **The link weight alone is not enough.** With only the Laplacian and the link weight `¼`,
the turning body leaves `28·M·s³·K_i`. -/
theorem turning_link_weight_alone (M : ℤ) (i : Fin 3) :
    4 * P.lap (turning2 P M i) + link P M 1 (turning1 P) i
      = 28 * (M : A) * P.s ^ 3 * K P i := by
  have h1 := slope_grad_K P M i
  have h4 := lap_U_K P M i
  unfold turning2 link turning1
  have e : P.lap (2 * (U P M * K P i)) = 2 * P.lap (U P M * K P i) := by
    have := Space.lap_int_mul P 2 (U P M * K P i)
    simpa using this
  rw [e]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul]
  push_cast
  linear_combination 8 * h4 - 2 * h1

end TopDown.Einstein.FlowSecondOrder
