import Mathlib

/-!
# The tensor count repairs the ruler at second order (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-055, EIN-096
**Shows:**
- Formalises top-down statements including DD_sq, lap_sq, repair_second_order, lap_add, lap_D, gauge_trace.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.RulerRepair

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- The Laplacian. -/
def lap (x : A) : A := D 0 (D 0 x) + D 1 (D 1 x) + D 2 (D 2 x)

/-- The gradient squared. -/
def grad2 (u : A) : A := D 0 u ^ 2 + D 1 u ^ 2 + D 2 u ^ 2

/-- Kronecker's delta. -/
def dl (i j : Fin 3) : A := if i = j then 1 else 0

theorem DD_sq (i j : Fin 3) (u : A) :
    D i (D j (u * u)) = (D i u * D j u + u * D i (D j u)) + (D i u * D j u + u * D i (D j u)) := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  ring

theorem lap_sq (u : A) (hu : lap D u = 0) : lap D (u * u) = grad2 D u + grad2 D u := by
  unfold lap at hu ⊢
  unfold grad2
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  linear_combination (2 * u) * hu

/-- **The tensor count repairs the ruler at second order.** With `H_ij = u²·δ_ij − 8·χ_ij` (twice
the added part of the ruler), the bracket of the linear expression for `H`, plus twice what the
ruler leaves, is zero. -/
theorem repair_second_order (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u : A)
    (χ : Fin 3 → Fin 3 → A) (hu : lap D u = 0)
    (hlap : ∀ i j, lap D (χ i j) = D i u * D j u)
    (hdiv : ∀ i, (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2))
        + (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)) = u * D i u)
    (htr : (χ 0 0 + χ 1 1 + χ 2 2) + (χ 0 0 + χ 1 1 + χ 2 2) = u * u) (i j : Fin 3) :
    2 * D i (D j (u * u))
      - 8 * ((D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
          + (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2))))
      - dl i j * lap D (u * u) + 8 * lap D (χ i j)
      - 3 * D i (D j (u * u)) + 8 * D i (D j (χ 0 0 + χ 1 1 + χ 2 2))
      + 2 * (u * D i (D j u) - 3 * (D i u * D j u) + dl i j * grad2 D u) = 0 := by
  have eX := DD_sq D i j u
  have eL := lap_sq D u hu
  have e1 : (D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
      + (D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
      = D i u * D j u + u * D i (D j u) := by
    have h := congrArg (D i) (hdiv j)
    simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
    rw [hD 0 i, hD 1 i, hD 2 i]
    linear_combination h
  have e2 : (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2)))
      + (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2)))
      = D i u * D j u + u * D i (D j u) := by
    have h := congrArg (D j) (hdiv i)
    simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
    rw [hD 0 j, hD 1 j, hD 2 j, hD i j u]
    linear_combination h
  have eT : D i (D j (χ 0 0 + χ 1 1 + χ 2 2)) + D i (D j (χ 0 0 + χ 1 1 + χ 2 2))
      = D i (D j (u * u)) := by
    have h := congrArg (fun z => D i (D j z)) htr
    simp only [map_add] at h ⊢
    exact h
  linear_combination (3 : A) * eX - 4 * e1 - 4 * e2 - dl i j * eL + 8 * hlap i j + 4 * eT

theorem lap_add (x y : A) : lap D (x + y) = lap D x + lap D y := by
  unfold lap; simp only [map_add]; ring

theorem lap_D (hD : ∀ a b x, D a (D b x) = D b (D a x)) (k : Fin 3) (x : A) :
    lap D (D k x) = D k (lap D x) := by
  have c : ∀ a, D a (D a (D k x)) = D k (D a (D a x)) := fun a => by
    rw [hD a k x, hD a k (D a x)]
  unfold lap
  rw [c 0, c 1, c 2, map_add, map_add]

/-- **The trace condition is consistent with the source**: the Laplacian of twice the trace of
`χ` is that of `u²`. -/
theorem gauge_trace (u : A) (χ : Fin 3 → Fin 3 → A) (hu : lap D u = 0)
    (hlap : ∀ i j, lap D (χ i j) = D i u * D j u) :
    lap D ((χ 0 0 + χ 1 1 + χ 2 2) + (χ 0 0 + χ 1 1 + χ 2 2)) = lap D (u * u) := by
  rw [lap_sq D u hu, lap_add, lap_add, lap_add, hlap, hlap, hlap]
  unfold grad2
  ring

/-- **The divergence condition is consistent with the source**: the Laplacian of twice the
divergence of `χ` is that of `u·∂ᵢu`. -/
theorem gauge_divergence (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u : A)
    (χ : Fin 3 → Fin 3 → A) (hu : lap D u = 0)
    (hlap : ∀ i j, lap D (χ i j) = D i u * D j u) (i : Fin 3) :
    lap D ((D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)) + (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)))
      = lap D (u * D i u) := by
  have h3 : D 0 (D 0 (D i u)) + D 1 (D 1 (D i u)) + D 2 (D 2 (D i u)) = 0 := by
    have := lap_D D hD i u
    unfold lap at this hu
    rw [this, hu, map_zero]
  rw [lap_add, lap_add, lap_add, lap_D D hD, lap_D D hD, lap_D D hD, hlap, hlap, hlap]
  unfold lap at hu ⊢
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  first
    | linear_combination (2 * D i u) * hu - u * h3
    | linear_combination (D i u) * hu - u * h3
    | linear_combination (D i u) * hu
    | linear_combination (2 * D i u) * hu
    | linear_combination (D i u) * hu + u * h3
    | linear_combination (2 * D i u) * hu + u * h3

end TopDown.Einstein.RulerRepair
