import TopDown.Einstein.RulerRepair

/-!
# The weight of the ruler by direction: what is forced and what is not (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-057
**Shows:**
- Formalises top-down statements including forced_shape, forced_field_repairs, ruler_is_a_square, repair_weight.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.ForcedStress

open TopDown.Einstein.RulerRepair

/-- **What the field must write into the ruler by direction**: the slope of
`(δ − h + ½·δ·tr h)·g·g` in each `h i j`. -/
theorem forced_shape (g : Fin 3 → ℝ) (h : Fin 3 → Fin 3 → ℝ) :
    ∑ k, ∑ l, (-(h k l) + (if k = l then (1 / 2) * (h 0 0 + h 1 1 + h 2 2) else 0)) * (g k * g l) =
      ∑ i, ∑ j, h i j *
        (-(g i * g j) + (if i = j then (1 / 2) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) else 0)) := by
  simp [Fin.sum_univ_three]
  ring

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- **A ruler part with the forced source repairs two bodies.** With
`H i j = −u²·δ i j − 4·τ i j` (twice the added part), the linear expression for `H`, plus twice
what the first paper's ruler leaves, is zero. -/
theorem forced_field_repairs (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u : A)
    (τ : Fin 3 → Fin 3 → A) (hu : lap D u = 0)
    (hlap : ∀ i j, lap D (τ i j) = 2 * (D i u * D j u) - dl i j * grad2 D u)
    (hdiv : ∀ i, D 0 (τ i 0) + D 1 (τ i 1) + D 2 (τ i 2) = 0)
    (htr : (τ 0 0 + τ 1 1 + τ 2 2) + (τ 0 0 + τ 1 1 + τ 2 2) = -(u * u)) (i j : Fin 3) :
    -2 * D i (D j (u * u))
      - 4 * ((D 0 (D i (τ j 0)) + D 1 (D i (τ j 1)) + D 2 (D i (τ j 2)))
          + (D 0 (D j (τ i 0)) + D 1 (D j (τ i 1)) + D 2 (D j (τ i 2))))
      + dl i j * lap D (u * u) + 4 * lap D (τ i j)
      + 3 * D i (D j (u * u)) + 4 * D i (D j (τ 0 0 + τ 1 1 + τ 2 2))
      + 2 * (u * D i (D j u) - 3 * (D i u * D j u) + dl i j * grad2 D u) = 0 := by
  have eX := DD_sq D i j u
  have eL := lap_sq D u hu
  have e1 : D 0 (D i (τ j 0)) + D 1 (D i (τ j 1)) + D 2 (D i (τ j 2)) = 0 := by
    have h := congrArg (D i) (hdiv j)
    simp only [map_add, map_zero] at h
    rw [hD 0 i, hD 1 i, hD 2 i]
    exact h
  have e2 : D 0 (D j (τ i 0)) + D 1 (D j (τ i 1)) + D 2 (D j (τ i 2)) = 0 := by
    have h := congrArg (D j) (hdiv i)
    simp only [map_add, map_zero] at h
    rw [hD 0 j, hD 1 j, hD 2 j]
    exact h
  have eT : D i (D j (τ 0 0 + τ 1 1 + τ 2 2)) + D i (D j (τ 0 0 + τ 1 1 + τ 2 2))
      = -D i (D j (u * u)) := by
    have h := congrArg (fun z => D i (D j z)) htr
    simp only [map_add, map_neg] at h ⊢
    exact h
  linear_combination (-4 : A) * e1 - 4 * e2 + dl i j * eL + 4 * hlap i j + 2 * eT - eX

/-- **The ruler is a square and one part by direction.** The first paper's ruler to second order,
`1 + 2u + (3/2)u²`, with the added part `−½u² − 2τ`, doubled. -/
theorem ruler_is_a_square (u τ : ℝ) :
    2 * (1 + 2 * u + 3 / 2 * u ^ 2) + (-(u ^ 2) - 4 * τ) = 2 * ((1 + u) ^ 2 - 2 * τ) := by
  ring

/-- **The weight is four**: `−2τ`, with `τ` sourced by twice the stress shape, is `−4` times a
part sourced by the stress shape itself. -/
theorem repair_weight (p q s : ℝ) (hs : s = p - q / 2) : -2 * (2 * p - q) = -4 * s := by
  rw [hs]
  ring

end TopDown.Einstein.ForcedStress
