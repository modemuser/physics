import TopDown.Einstein.SixEquationsLeftover

/-!
# Two bodies let go: the repair closes exactly when the flow changes by their fall (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-068, EIN-096, MAT-021
**Shows:**
- Formalises top-down statements including repair_with_mismatch, repair_let_go, force_is_newton_less_coulomb.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.TwoBodiesLetGo

open TopDown.Einstein.RulerRepair TopDown.Einstein.SixEquationsLeftover

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- **The repair with a mismatch.** -/
theorem repair_with_mismatch (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A)
    (χ : Fin 3 → Fin 3 → A) (R : Fin 3 → A) (hu : RulerRepair.lap D u = 0) (hv : RulerRepair.lap D v = 0)
    (hlap : ∀ i j, RulerRepair.lap D (χ i j) = D i u * D j v + D j u * D i v)
    (hdiv : ∀ i, (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2))
        + (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)) = D i (χ 0 0 + χ 1 1 + χ 2 2) + R i)
    (i j : Fin 3) :
    4 * D i (D j (u * v))
      - 8 * ((D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
          + (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2))))
      - 2 * dl i j * RulerRepair.lap D (u * v) + 8 * RulerRepair.lap D (χ i j)
      - 6 * D i (D j (u * v)) + 8 * D i (D j (χ 0 0 + χ 1 1 + χ 2 2))
      + 2 * (u * D i (D j v) + v * D i (D j u) - 3 * (D i u * D j v + D j u * D i v)
          + 2 * dl i j * dot3 D u v) = -(4 * (D i (R j) + D j (R i))) := by
  have eX : D i (D j (u * v)) =
      u * D i (D j v) + v * D i (D j u) + D i u * D j v + D j u * D i v := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add]; ring
  have eL := lap_mul D u v hu hv
  have e1 : (D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
      + (D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
      = D i (D j (χ 0 0 + χ 1 1 + χ 2 2)) + D i (R j) := by
    have h := congrArg (D i) (hdiv j)
    simp only [map_add] at h ⊢
    rw [hD 0 i, hD 1 i, hD 2 i]
    linear_combination h
  have e2 : (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2)))
      + (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2)))
      = D i (D j (χ 0 0 + χ 1 1 + χ 2 2)) + D j (R i) := by
    have h := congrArg (D j) (hdiv i)
    simp only [map_add] at h ⊢
    rw [hD 0 j, hD 1 j, hD 2 j, hD i j (χ 0 0), hD i j (χ 1 1), hD i j (χ 2 2)]
    linear_combination h
  linear_combination (-2 : A) * eX - 4 * e1 - 4 * e2 - 2 * dl i j * eL + 8 * hlap i j

/-- **Let go.** With the flow's change in time `Ḣ = −4R`, the bracket in space and time (the
space bracket less the slopes of `Ḣ`) plus twice the cross term is nothing. -/
theorem repair_let_go (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A)
    (χ : Fin 3 → Fin 3 → A) (R Hd : Fin 3 → A) (hu : RulerRepair.lap D u = 0)
    (hv : RulerRepair.lap D v = 0)
    (hlap : ∀ i j, RulerRepair.lap D (χ i j) = D i u * D j v + D j u * D i v)
    (hdiv : ∀ i, (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2))
        + (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)) = D i (χ 0 0 + χ 1 1 + χ 2 2) + R i)
    (hflow : ∀ j, Hd j = -(4 * R j)) (i j : Fin 3) :
    4 * D i (D j (u * v))
      - 8 * ((D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
          + (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2))))
      - 2 * dl i j * RulerRepair.lap D (u * v) + 8 * RulerRepair.lap D (χ i j)
      - 6 * D i (D j (u * v)) + 8 * D i (D j (χ 0 0 + χ 1 1 + χ 2 2))
      - (D i (Hd j) + D j (Hd i))
      + 2 * (u * D i (D j v) + v * D i (D j u) - 3 * (D i u * D j v + D j u * D i v)
          + 2 * dl i j * dot3 D u v) = 0 := by
  have h := repair_with_mismatch D hD u v χ R hu hv hlap hdiv i j
  have d4 : ∀ k, D k (4 : A) = 0 := fun k => by
    have : (4 : A) = ((4 : ℤ) : A) := by norm_num
    rw [this]; exact (D k).map_intCast 4
  have e : ∀ a b, D a (Hd b) = -(4 * D a (R b)) := fun a b => by
    rw [hflow b, map_neg, Derivation.leibniz, d4]; simp
  linear_combination h - e i j - e j i

/-- **The forces are Newton's less Coulomb's.** -/
theorem force_is_newton_less_coulomb (A1 A2 B1 B2 : A) :
    2 * (A1 * B2 + A2 * B1) = (A1 + B1) * (A2 + B2) - (A1 - B1) * (A2 - B2) := by ring

end TopDown.Einstein.TwoBodiesLetGo
