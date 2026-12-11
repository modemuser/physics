import TopDown.Charge.EinsteinMaxwell

/-!
# The one-shape bracket: nothing for one centre, not nothing for two (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-014
**Shows:**
- `shapeTerm_one_centre`: for `g = c/r` (`c` constant) the bracket is nothing for every spatial `i, j`. (So with one body the leftover of `one_shape_ricci_ij` is nothing.)
- `shapeTerm_two_centres`: for `g = c₁/r₁ + c₂/r₂` the bracket for `i = j = 1` equals `c₁c₂·crossE`, an explicit expression `crossE` in the coordinate differences to the two centres and the two distances (the `c₁²` and `c₂²` parts are the one-centre brackets and vanish).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.OneShapeBracket
open TopDown.Charge.EinsteinMaxwell

open Finset TopDown.Statics.Curvature.RicciHarmonic TopDown.Einstein.RicciTwoShares

noncomputable section

variable {A : Type*} [Field A] [CharZero A] {D : Fin 4 → Derivation ℚ A A}

/-- `r` is the distance from the centre `p` in the coordinates `x`: coordinates, constant centre,
`r ≠ 0`, `r² = Σⱼ (xⱼ − pⱼ)²`. -/
structure IsDist (D : Fin 4 → Derivation ℚ A A) (x p : Fin 4 → A) (r : A) : Prop where
  x_slope : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → D i (x j) = if i = j then 1 else 0
  p_const : ∀ i k : Fin 4, D i (p k) = 0
  r_ne : r ≠ 0
  r_sq : r ^ 2 = (x 1 - p 1) ^ 2 + (x 2 - p 2) ^ 2 + (x 3 - p 3) ^ 2

namespace IsDist

variable {x p : Fin 4 → A} {r : A}

/-- `Dᵢ(xⱼ − pⱼ) = δᵢⱼ`. -/
lemma D_u (h : IsDist D x p r) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    D i (x j - p j) = if i = j then 1 else 0 := by
  rw [map_sub, h.x_slope i j hi hj, h.p_const]; simp

/-- `r·Dᵢr = xᵢ − pᵢ`. -/
lemma r_D (h : IsDist D x p r) {i : Fin 4} (hi : i ≠ 0) : r * D i r = x i - p i := by
  have e : D i (r ^ 2) = D i ((x 1 - p 1) ^ 2 + (x 2 - p 2) ^ 2 + (x 3 - p 3) ^ 2) := by
    rw [h.r_sq]
  simp only [map_add, Derivation.leibniz_pow] at e
  rw [h.D_u hi (by decide : (1 : Fin 4) ≠ 0), h.D_u hi (by decide : (2 : Fin 4) ≠ 0),
    h.D_u hi (by decide : (3 : Fin 4) ≠ 0)] at e
  fin_cases i
  · exact absurd rfl hi
  all_goals (simp at e ⊢; exact e)

/-- `Dᵢr = (xᵢ − pᵢ)/r`. -/
lemma D_r (h : IsDist D x p r) {i : Fin 4} (hi : i ≠ 0) : D i r = (x i - p i) / r := by
  rw [eq_div_iff h.r_ne, mul_comm]; exact h.r_D hi

variable {c : A}

/-- `Dᵢ(c/r) = −c·(xᵢ − pᵢ)/r³` for constant `c`. -/
lemma D_g (h : IsDist D x p r) (hc : ∀ i, D i c = 0) {i : Fin 4} (hi : i ≠ 0) :
    D i (c / r) = -c * (x i - p i) / r ^ 3 := by
  have := h.r_ne
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hc, h.D_r hi,
    smul_eq_mul]
  field_simp
  ring

/-- `DⱼDᵢ(c/r) = −c·δᵢⱼ/r³ + 3c·(xᵢ − pᵢ)(xⱼ − pⱼ)/r⁵`. -/
lemma DD_g (h : IsDist D x p r) (hc : ∀ i, D i c = 0) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    D j (D i (c / r)) =
      -c * (if i = j then 1 else 0) / r ^ 3 + 3 * c * (x i - p i) * (x j - p j) / r ^ 5 := by
  have := h.r_ne
  rw [h.D_g hc hi]
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hc, h.D_r hj,
    map_neg, map_sub, h.x_slope j i hj hi, h.p_const, smul_eq_mul, Derivation.leibniz_pow]
  have e : (if j = i then (1 : A) else 0) = if i = j then 1 else 0 := by simp [eq_comm]
  rw [e]
  have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ this
  field_simp
  linear_combination (3 * c * r * (x i - p i) * (x j - p j)) * hr1

/-- Spatial gradient squared: `|∇(c/r)|² = c²·r²/r⁶`, as the sum of squares. -/
lemma grad2_g (h : IsDist D x p r) (hc : ∀ i, D i c = 0) :
    grad2 D (c / r) = c ^ 2 / r ^ 4 := by
  have := h.r_ne
  unfold grad2
  rw [h.D_g hc (by decide : (1 : Fin 4) ≠ 0), h.D_g hc (by decide : (2 : Fin 4) ≠ 0),
    h.D_g hc (by decide : (3 : Fin 4) ≠ 0)]
  have e : (-c * (x 1 - p 1) / r ^ 3) ^ 2 + (-c * (x 2 - p 2) / r ^ 3) ^ 2 +
      (-c * (x 3 - p 3) / r ^ 3) ^ 2 =
      c ^ 2 * ((x 1 - p 1) ^ 2 + (x 2 - p 2) ^ 2 + (x 3 - p 3) ^ 2) / r ^ 6 := by
    field_simp
  rw [e, ← h.r_sq]
  field_simp
end IsDist

/-- **One centre: the bracket is nothing.** For `g = c/r`, with `c` constant and `r` the distance
from a centre, `g·DᵢDⱼg − 3·Dᵢg·Dⱼg + δᵢⱼ|∇g|² = 0` for all spatial `i, j`. -/
theorem shapeTerm_one_centre {x p : Fin 4 → A} {r c : A} (h : IsDist D x p r)
    (hc : ∀ i, D i c = 0) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    shapeTerm D (c / r) i j = 0 := by
  have := h.r_ne
  unfold shapeTerm
  rw [h.DD_g hc hj hi, h.D_g hc hi, h.D_g hc hj]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, h.grad2_g hc]
    field_simp
    ring
  · simp only [hij, Ne.symm hij, ite_false]
    field_simp
    ring

/-- The cross part of the bracket for two centres, for `i = j = 1`, in the coordinate differences
`u = x − p₁` and `w = x − p₂` and the distances `r₁, r₂` (a formula in numbers). -/
def crossE {K : Type*} [Field K] (u₁ u₂ u₃ w₁ w₂ w₃ r₁ r₂ : K) : K :=
  (1 / r₁) * (-1 / r₂ ^ 3 + 3 * w₁ ^ 2 / r₂ ^ 5) +
    (1 / r₂) * (-1 / r₁ ^ 3 + 3 * u₁ ^ 2 / r₁ ^ 5) -
    6 * u₁ * w₁ / (r₁ ^ 3 * r₂ ^ 3) + 2 * (u₁ * w₁ + u₂ * w₂ + u₃ * w₃) / (r₁ ^ 3 * r₂ ^ 3)

/-- **Two centres: the bracket is the cross term.** For `g = c₁/r₁ + c₂/r₂` with constants `c₁, c₂`
and two centres, the bracket for `i = j = 1` is `c₁c₂` times `crossE` of the coordinate
differences and distances. -/
theorem shapeTerm_two_centres {x p q : Fin 4 → A} {r₁ r₂ c₁ c₂ : A} (h₁ : IsDist D x p r₁)
    (h₂ : IsDist D x q r₂) (hc₁ : ∀ i, D i c₁ = 0) (hc₂ : ∀ i, D i c₂ = 0) :
    shapeTerm D (c₁ / r₁ + c₂ / r₂) 1 1 =
      c₁ * c₂ * crossE (x 1 - p 1) (x 2 - p 2) (x 3 - p 3) (x 1 - q 1) (x 2 - q 2) (x 3 - q 3)
        r₁ r₂ := by
  have n1 := h₁.r_ne
  have n2 := h₂.r_ne
  have z1 := shapeTerm_one_centre h₁ hc₁ (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
  have z2 := shapeTerm_one_centre h₂ hc₂ (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
  have key : shapeTerm D (c₁ / r₁ + c₂ / r₂) 1 1 =
      shapeTerm D (c₁ / r₁) 1 1 + shapeTerm D (c₂ / r₂) 1 1 +
        ((c₁ / r₁) * D 1 (D 1 (c₂ / r₂)) + (c₂ / r₂) * D 1 (D 1 (c₁ / r₁)) -
          3 * (2 * (D 1 (c₁ / r₁) * D 1 (c₂ / r₂))) +
          2 * (D 1 (c₁ / r₁) * D 1 (c₂ / r₂) + D 2 (c₁ / r₁) * D 2 (c₂ / r₂) +
            D 3 (c₁ / r₁) * D 3 (c₂ / r₂))) := by
    unfold shapeTerm grad2
    simp only [map_add, ite_true]
    ring
  rw [key, z1, z2]
  have d1 := (by decide : (1 : Fin 4) ≠ 0)
  have d2 := (by decide : (2 : Fin 4) ≠ 0)
  have d3 := (by decide : (3 : Fin 4) ≠ 0)
  rw [h₁.DD_g hc₁ d1 d1, h₂.DD_g hc₂ d1 d1, h₁.D_g hc₁ d1, h₂.D_g hc₂ d1, h₁.D_g hc₁ d2,
    h₂.D_g hc₂ d2, h₁.D_g hc₁ d3, h₂.D_g hc₂ d3]
  unfold crossE
  simp only [ite_true]
  field_simp
  ring

/-- **The cross formula is not nothing at a point.** Centres `3` apart on the first axis; the point
`(3,4,0)` from the first centre, `(0,4,0)` from the second, distances `5` and `4`. -/
theorem crossE_point : crossE (3 : ℚ) 4 0 0 4 0 5 4 = 207 / 200000 := by
  unfold crossE; norm_num

theorem crossE_point_ne : crossE (3 : ℚ) 4 0 0 4 0 5 4 ≠ 0 := by
  rw [crossE_point]; norm_num

end

end TopDown.Charge.OneShapeBracket
