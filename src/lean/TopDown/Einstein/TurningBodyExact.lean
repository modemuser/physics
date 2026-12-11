import TopDown.Einstein.FlowSecondOrder

/-!
# The flow of a slowly turning body in its own field, exact in the mass (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-080
**Shows:**
- Formalises top-down statements including D_inv_minus, D_inv_plus, slope_sq, slope_dot_K, hess_dot_K, D_div_K.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

set_option linter.unusedSimpArgs false

namespace TopDown.Einstein.TurningBodyExact

open TopDown.Einstein.FrameDragging TopDown.Einstein.OneBodyCount TopDown.Einstein.FlowSecondOrder

variable {A : Type*} [CommRing A] (P : Space A)

/-- The divergence of a weight times the curl table of a field:
`Σ_j ∂_j (W·(∂_j F_i − ∂_i F_j))`. -/
def curlDiv (W : A) (F : Fin 3 → A) (i : Fin 3) : A :=
  P.D 0 (W * (P.D 0 (F i) - P.D i (F 0))) + P.D 1 (W * (P.D 1 (F i) - P.D i (F 1)))
    + P.D 2 (W * (P.D 2 (F i) - P.D i (F 2)))

/-- The weight `N³/L = (1 − u)³·b⁵`, with `b` the inverse of `1 + u`. -/
def weight (m : ℤ) (b : A) : A := (1 - U P m) ^ 3 * b ^ 5

/-- The offsets `F_i = −2·K_i·a²`, with `a` the inverse of `1 − u`. -/
def offsets (a : A) (i : Fin 3) : A := -2 * K P i * a ^ 2

/-! ## The two inverses -/

/-- The slope of the inverse of `1 − u`: `∂_j a = a²·∂_j u`. -/
theorem D_inv_minus (m : ℤ) (a : A) (ha : a * (1 - U P m) = 1) (j : Fin 3) :
    P.D j a = a ^ 2 * P.D j (U P m) := by
  have h := congrArg (P.D j) ha
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul] at h
  linear_combination a * h - P.D j a * ha

/-- The slope of the inverse of `1 + u`: `∂_j b = −b²·∂_j u`. -/
theorem D_inv_plus (m : ℤ) (b : A) (hb : b * (1 + U P m) = 1) (j : Fin 3) :
    P.D j b = -(b ^ 2 * P.D j (U P m)) := by
  have h := congrArg (P.D j) hb
  simp only [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, smul_eq_mul] at h
  linear_combination b * h - P.D j b * hb

/-! ## Facts about `u` and `K` -/

/-- The slope of `u` squared is `m·s³·u`. -/
theorem slope_sq (m : ℤ) :
    P.D 0 (U P m) ^ 2 + P.D 1 (U P m) ^ 2 + P.D 2 (U P m) ^ 2 = (m : A) * P.s ^ 3 * U P m := by
  have h := g_sq P m
  unfold g at h
  rw [h]
  unfold U
  simp only [zsmul_eq_mul]
  ring

/-- The slope of `u` is at right angles to `K`. -/
theorem slope_dot_K (m : ℤ) :
    P.D 0 (U P m) * K P 0 + P.D 1 (U P m) * K P 1 + P.D 2 (U P m) * K P 2 = 0 := by
  unfold U K
  simp only [map_zsmul, P.Ds, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  simp only [zsmul_eq_mul]
  ring

/-- The second slopes of `u` into `K`: `(∂_j ∂_i u)·K_j = −m·s³·K_i`. -/
theorem hess_dot_K (m : ℤ) (i : Fin 3) :
    P.D 0 (P.D i (U P m)) * K P 0 + P.D 1 (P.D i (U P m)) * K P 1
      + P.D 2 (P.D i (U P m)) * K P 2 = -((m : A) * P.s ^ 3 * K P i) := by
  unfold U K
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

/-- The slope of the divergence of `K` is zero, written with the derivations in the other
order. -/
theorem D_div_K (i : Fin 3) :
    P.D 0 (P.D i (K P 0)) + P.D 1 (P.D i (K P 1)) + P.D 2 (P.D i (K P 2)) = 0 := by
  have h := congrArg (P.D i) (turning_div P)
  simp only [map_add, map_zero] at h
  rw [P.comm 0 i, P.comm 1 i, P.comm 2 i]
  exact h

/-! ## The general statement -/

/-- **The divergence of a weighted curl of `φ·K`.** Let the weight `W` and the factor `φ` depend
on the place only through `u`, with derivatives `W'`, `φ'`, `φ''`. Then the divergence of `W`
times the curl table of `φ·K` is `m·s³·K_i·(W'·(φ'·u + φ) + W·(φ''·u + 4·φ'))`. -/
theorem weighted_curl (m : ℤ) (W Wp φ φp φpp : A)
    (hW : ∀ j, P.D j W = Wp * P.D j (U P m))
    (hφ : ∀ j, P.D j φ = φp * P.D j (U P m))
    (hφp : ∀ j, P.D j φp = φpp * P.D j (U P m)) (i : Fin 3) :
    curlDiv P W (fun k => φ * K P k) i
      = (m : A) * P.s ^ 3 * K P i * (Wp * (φp * U P m + φ) + W * (φpp * U P m + 4 * φp)) := by
  have f1 := slope_sq P m
  have f2 := slope_dot_K P m
  have f3 := slope_grad_K P m i
  have f4 := slope_grad_K_transposed P m i
  have f5 := lap_U P m
  have f6 := turning_first_order P i
  have f7 := turning_div P
  have f8 := hess_dot_K P m i
  have f9 := D_div_K P i
  unfold g at f3 f4
  unfold Space.lap at f5 f6
  unfold curlDiv
  simp only [Derivation.leibniz, map_add, map_sub, smul_eq_mul, hW, hφ, hφp]
  linear_combination
    Wp * (φp * K P i * f1 + φ * f3 - φp * P.D i (U P m) * f2 - φ * f4)
    + W * (φpp * K P i * f1 + φp * K P i * f5 + 2 * φp * f3 + φ * f6
      - φpp * P.D i (U P m) * f2 - φp * f8 - φp * P.D i (U P m) * f7 - φp * f4 - φ * f9)

/-! ## The factor of the offsets -/

/-- The offsets are `φ·K` with `φ = −2·a²`. -/
theorem offsets_eq (a : A) : offsets P a = fun k => (-2 * a ^ 2) * K P k := by
  funext k; unfold offsets; ring

/-- The slope of `φ = −2·a²` is `−4·a³` times the slope of `u`. -/
theorem D_factor (m : ℤ) (a : A) (ha : a * (1 - U P m) = 1) (j : Fin 3) :
    P.D j (-2 * a ^ 2) = (-4 * a ^ 3) * P.D j (U P m) := by
  have h2 : P.D j (2 : A) = 0 := by
    have := Derivation.map_natCast (P.D j) 2
    simpa using this
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    D_inv_minus P m a ha, map_neg, h2]
  push_cast
  ring

/-- The slope of `φ' = −4·a³` is `−12·a⁴` times the slope of `u`. -/
theorem D_factor' (m : ℤ) (a : A) (ha : a * (1 - U P m) = 1) (j : Fin 3) :
    P.D j (-4 * a ^ 3) = (-12 * a ^ 4) * P.D j (U P m) := by
  have h2 : P.D j (4 : A) = 0 := by
    have := Derivation.map_natCast (P.D j) 4
    simpa using this
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    D_inv_minus P m a ha, map_neg, h2]
  push_cast
  ring

/-! ## The weight `N³/L` -/

/-- **The turning body in its own field, exact in the mass.** With `u = m/r`, `a` the inverse
of `1 − u` and `b` the inverse of `1 + u`, the weight `N³/L = (1 − u)³·b⁵` and the offsets
`F_i = −2·K_i·a²`: the divergence of the weight times the curl table of the offsets is zero. -/
theorem turning_exact (m : ℤ) (a b : A) (ha : a * (1 - U P m) = 1) (hb : b * (1 + U P m) = 1)
    (i : Fin 3) :
    curlDiv P (weight P m b) (offsets P a) i = 0 := by
  have hW : ∀ j, P.D j (weight P m b)
      = (-(3 * (1 - U P m) ^ 2 * b ^ 5) - 5 * (1 - U P m) ^ 3 * b ^ 6) * P.D j (U P m) := by
    intro j
    unfold weight
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul, D_inv_plus P m b hb]
    push_cast
    ring
  rw [offsets_eq, weighted_curl P m _ _ _ _ _ hW (D_factor P m a ha) (D_factor' P m a ha) i]
  have h2 : a ^ 2 * (1 - U P m) ^ 2 = 1 := by linear_combination (a * (1 - U P m) + 1) * ha
  have h3 : a ^ 3 * (1 - U P m) ^ 3 = 1 := by
    linear_combination (a ^ 2 * (1 - U P m) ^ 2 + a * (1 - U P m) + 1) * ha
  unfold weight
  linear_combination (m : A) * P.s ^ 3 * K P i *
    (12 * b ^ 5 * a * U P m * h2 + 6 * b ^ 5 * h2 + 20 * b ^ 6 * U P m * h3
      + 10 * (1 - U P m) * b ^ 6 * h2 - 12 * b ^ 5 * a * U P m * h3 - 16 * b ^ 5 * h3
      + 10 * b ^ 5 * hb)

/-- The explicit form of `turning_exact`: the sum over `j` of
`∂_j (w·(∂_j F_i − ∂_i F_j))` is zero. -/
theorem turning_exact' (m : ℤ) (a b : A) (ha : a * (1 - U P m) = 1) (hb : b * (1 + U P m) = 1)
    (i : Fin 3) :
    ∑ j : Fin 3, P.D j ((1 - U P m) ^ 3 * b ^ 5
      * (P.D j (-2 * K P i * a ^ 2) - P.D i (-2 * K P j * a ^ 2))) = 0 := by
  have h := turning_exact P m a b ha hb i
  unfold curlDiv weight offsets at h
  rw [Fin.sum_univ_three]
  exact h

/-! ## The weight `N²/L` -/

/-- The weight `N²/L = (1 − u)²·b³`. -/
def weightSq (m : ℤ) (b : A) : A := (1 - U P m) ^ 2 * b ^ 3

/-- **The weight is pinned.** With the weight `N²/L` in place of `N³/L` the same offsets leave
`2·m·s³·(u − 3)·a²·b³·K_i`. -/
theorem weight_matters (m : ℤ) (a b : A) (ha : a * (1 - U P m) = 1) (hb : b * (1 + U P m) = 1)
    (i : Fin 3) :
    curlDiv P (weightSq P m b) (offsets P a) i
      = 2 * (m : A) * P.s ^ 3 * (U P m - 3) * a ^ 2 * b ^ 3 * K P i := by
  have hW : ∀ j, P.D j (weightSq P m b)
      = (-(2 * (1 - U P m) * b ^ 3) - 3 * (1 - U P m) ^ 2 * b ^ 4) * P.D j (U P m) := by
    intro j
    unfold weightSq
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul, D_inv_plus P m b hb]
    push_cast
    ring
  rw [offsets_eq, weighted_curl P m _ _ _ _ _ hW (D_factor P m a ha) (D_factor' P m a ha) i]
  have h2 : a ^ 2 * (1 - U P m) ^ 2 = 1 := by linear_combination (a * (1 - U P m) + 1) * ha
  unfold weightSq
  linear_combination (m : A) * P.s ^ 3 * K P i *
    (8 * a ^ 2 * U P m * b ^ 3 * ha + 4 * a * b ^ 3 * ha + 12 * a * U P m * b ^ 4 * h2
      + 6 * b ^ 4 * h2 - 12 * a ^ 2 * U P m * b ^ 3 * h2 - 16 * a * b ^ 3 * h2
      + 6 * b ^ 3 * (a * ha + a * hb - b * ha))

end TopDown.Einstein.TurningBodyExact
