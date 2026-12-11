import Mathlib

/-!
# The tensor count of point bodies in closed form (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-069
**Shows:**
- Formalises top-down statements including dist_facts, cos_fact, lap_log_perimeter, cross_source_lap, cross_source, mismatch_ops.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.ClosedFormCount

variable {A : Type*} [Field A] [CharZero A]

/-- The Laplacian in one family of slopes. -/
def lap3 (D : Fin 3 → Derivation ℚ A A) (f : A) : A :=
  D 0 (D 0 f) + D 1 (D 1 f) + D 2 (D 2 f)

/-- The product of two slopes in one family. -/
def gdot (D : Fin 3 → Derivation ℚ A A) (f g : A) : A :=
  D 0 f * D 0 g + D 1 f * D 1 g + D 2 f * D 2 g

section Triangle

variable (D : Fin 3 → Derivation ℚ A A)

/-- **A distance**: its slope, the slope's length, its Laplacian. -/
theorem dist_facts (ζ : Fin 3 → A) (r : A) (hr : r ≠ 0)
    (hζ : ∀ i j, D i (ζ j) = if i = j then 1 else 0)
    (hrel : r * r = ζ 0 * ζ 0 + ζ 1 * ζ 1 + ζ 2 * ζ 2) :
    (∀ i, D i r = ζ i / r) ∧ gdot D r r = 1 ∧ lap3 D r = 2 / r := by
  have hs : ∀ i, D i r = ζ i / r := by
    intro i
    have h := congrArg (D i) hrel
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hζ] at h
    rw [eq_div_iff hr]
    fin_cases i <;> simp at h ⊢ <;> linear_combination (1 / 2 : A) * h
  refine ⟨hs, ?_, ?_⟩
  · unfold gdot
    rw [hs 0, hs 1, hs 2]
    field_simp
    linear_combination -hrel
  · unfold lap3
    rw [hs 0, hs 1, hs 2]
    simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, hζ, hs]
    simp
    field_simp
    linear_combination hrel

/-- **The law of cosines** for two distances from the moved corner. -/
theorem cos_fact (ζ η : Fin 3 → A) (r1 r2 d : A) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0)
    (hs1 : ∀ i, D i r1 = ζ i / r1) (hs2 : ∀ i, D i r2 = η i / r2)
    (hr1 : r1 * r1 = ζ 0 * ζ 0 + ζ 1 * ζ 1 + ζ 2 * ζ 2)
    (hr2 : r2 * r2 = η 0 * η 0 + η 1 * η 1 + η 2 * η 2)
    (hd : d * d = (ζ 0 - η 0) * (ζ 0 - η 0) + (ζ 1 - η 1) * (ζ 1 - η 1) +
      (ζ 2 - η 2) * (ζ 2 - η 2)) :
    2 * r1 * r2 * gdot D r1 r2 = r1 ^ 2 + r2 ^ 2 - d ^ 2 := by
  unfold gdot
  rw [hs1 0, hs1 1, hs1 2, hs2 0, hs2 1, hs2 2]
  field_simp
  linear_combination -hr1 - hr2 + hd

/-- **The logarithm of a triangle's perimeter**: its Laplacian in one corner is one over the
product of the two sides that meet there. -/
theorem lap_log_perimeter (r1 r2 d ℓ : A) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0)
    (hS : r1 + r2 + d ≠ 0) (hg1 : gdot D r1 r1 = 1) (hg2 : gdot D r2 r2 = 1)
    (hcos : 2 * r1 * r2 * gdot D r1 r2 = r1 ^ 2 + r2 ^ 2 - d ^ 2)
    (hl1 : lap3 D r1 = 2 / r1) (hl2 : lap3 D r2 = 2 / r2) (hd : ∀ i, D i d = 0)
    (hℓ : ∀ i, D i ℓ = (D i r1 + D i r2) / (r1 + r2 + d)) :
    lap3 D ℓ = 1 / (r1 * r2) := by
  have key : lap3 D ℓ = (lap3 D r1 + lap3 D r2) / (r1 + r2 + d) -
      (gdot D r1 r1 + 2 * gdot D r1 r2 + gdot D r2 r2) / (r1 + r2 + d) ^ 2 := by
    unfold lap3 gdot
    rw [hℓ 0, hℓ 1, hℓ 2]
    simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, map_add,
      hd]
    field_simp
    ring
  have hc : gdot D r1 r2 = (r1 ^ 2 + r2 ^ 2 - d ^ 2) / (2 * r1 * r2) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)]
    linear_combination hcos
  rw [key, hl1, hl2, hg1, hg2, hc]
  field_simp
  ring

end Triangle

section Pair

variable (Dx Da Db : Fin 3 → Derivation ℚ A A)

/-- The piece of the tensor count between two bodies, unit strengths. -/
def chi (ℓ : A) (i j : Fin 3) : A := Da i (Db j ℓ) + Da j (Db i ℓ)

/-- **The pair piece's Laplacian** is the two bodies' slopes of the Laplacian of `ℓ`. -/
theorem cross_source_lap (hxa : ∀ i j f, Dx i (Da j f) = Da j (Dx i f))
    (hxb : ∀ i j f, Dx i (Db j f) = Db j (Dx i f)) (ℓ : A) (i j : Fin 3) :
    lap3 Dx (chi Da Db ℓ i j) = Da i (Db j (lap3 Dx ℓ)) + Da j (Db i (lap3 Dx ℓ)) := by
  unfold lap3 chi
  simp only [map_add, hxa, hxb]
  ring

/-- **The source of the pair piece.** -/
theorem cross_source (hxa : ∀ i j f, Dx i (Da j f) = Da j (Dx i f))
    (hxb : ∀ i j f, Dx i (Db j f) = Db j (Dx i f))
    (hba : ∀ i j f, Db i (Da j f) = Da j (Db i f)) (ℓ p q : A) (hL : lap3 Dx ℓ = p * q)
    (hpb : ∀ i, Db i p = 0) (hqa : ∀ i, Da i q = 0)
    (hpT : ∀ i, Dx i p + Da i p = 0) (hqT : ∀ i, Dx i q + Db i q = 0) (i j : Fin 3) :
    lap3 Dx (chi Da Db ℓ i j) = Dx i p * Dx j q + Dx j p * Dx i q := by
  rw [cross_source_lap Dx Da Db hxa hxb, hL]
  have e : ∀ a b, Da a (Db b (p * q)) = Dx a p * Dx b q := fun a b => by
    have h1 : Da a p = -Dx a p := by linear_combination hpT a
    have h2 : Db b q = -Dx b q := by linear_combination hqT b
    have h3 : Da a (Db b q) = 0 := by rw [← hba b a q, hqa, map_zero]
    have i1 : Db b (p * q) = p * Db b q := by simp [Derivation.leibniz, hpb]
    have i2 : Da a (p * Db b q) = p * Da a (Db b q) + Db b q * Da a p := by
      simp [Derivation.leibniz]
    rw [i1, i2, h3, h1, h2]; ring
  rw [e i j, e j i]

/-- **The mismatch in slopes**: twice the divergence less the slope of the trace is
`−2·(Db_i ∇²_a ℓ + Da_i ∇²_b ℓ)`. -/
theorem mismatch_ops (hxa : ∀ i j f, Dx i (Da j f) = Da j (Dx i f))
    (hxb : ∀ i j f, Dx i (Db j f) = Db j (Dx i f))
    (hba : ∀ i j f, Db i (Da j f) = Da j (Db i f))
    (haa : ∀ i j f, Da i (Da j f) = Da j (Da i f))
    (hbb : ∀ i j f, Db i (Db j f) = Db j (Db i f)) (ℓ : A)
    (hT : ∀ i, Dx i ℓ = -(Da i ℓ + Db i ℓ)) (i : Fin 3) :
    2 * (Dx 0 (chi Da Db ℓ i 0) + Dx 1 (chi Da Db ℓ i 1) + Dx 2 (chi Da Db ℓ i 2)) -
        Dx i (chi Da Db ℓ 0 0 + chi Da Db ℓ 1 1 + chi Da Db ℓ 2 2) =
      -(2 * (Db i (lap3 Da ℓ) + Da i (lap3 Db ℓ))) := by
  unfold chi lap3
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_neg, hxa, hxb, hT, hba,
      haa 1 0, haa 2 0, haa 2 1, hbb 1 0, hbb 2 0, hbb 2 1] <;>
    ring

/-- **The mismatch in closed form**: `−2·(p − q)·Db_i e`, with `p = 1/r₁`, `q = 1/r₂`,
`e = 1/d`. -/
theorem mismatch_closed (hxa : ∀ i j f, Dx i (Da j f) = Da j (Dx i f))
    (hxb : ∀ i j f, Dx i (Db j f) = Db j (Dx i f))
    (hba : ∀ i j f, Db i (Da j f) = Da j (Db i f))
    (haa : ∀ i j f, Da i (Da j f) = Da j (Da i f))
    (hbb : ∀ i j f, Db i (Db j f) = Db j (Db i f)) (ℓ p q e : A)
    (hT : ∀ i, Dx i ℓ = -(Da i ℓ + Db i ℓ))
    (hLa : lap3 Da ℓ = p * e) (hLb : lap3 Db ℓ = q * e)
    (hpb : ∀ i, Db i p = 0) (hqa : ∀ i, Da i q = 0) (heT : ∀ i, Da i e + Db i e = 0)
    (i : Fin 3) :
    2 * (Dx 0 (chi Da Db ℓ i 0) + Dx 1 (chi Da Db ℓ i 1) + Dx 2 (chi Da Db ℓ i 2)) -
        Dx i (chi Da Db ℓ 0 0 + chi Da Db ℓ 1 1 + chi Da Db ℓ 2 2) =
      -(2 * ((p - q) * Db i e)) := by
  rw [mismatch_ops Dx Da Db hxa hxb hba haa hbb ℓ hT i, hLa, hLb]
  have h : Da i e = -Db i e := by linear_combination heT i
  simp only [Derivation.leibniz, smul_eq_mul, hpb, hqa, h]
  ring

end Pair

section One

variable (D : Fin 3 → Derivation ℚ A A)

/-- The square of the distance. -/
def qd (ξ : Fin 3 → A) : A := ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2

/-- Twice the tensor count of one body alone, unit strength: `(q·δ_ij − ξᵢξⱼ)·w²`, `w = 1/q`. -/
def chiTwo (ξ : Fin 3 → A) (w : A) (i j : Fin 3) : A :=
  (qd ξ * (if i = j then 1 else 0) - ξ i * ξ j) * (w * w)

/-- The slope of `w = 1/q`. -/
lemma d_w (ξ : Fin 3 → A) (w : A) (hw : w = (qd ξ)⁻¹) (hq : qd ξ ≠ 0)
    (hξ : ∀ i j, D i (ξ j) = if i = j then 1 else 0) (k : Fin 3) :
    D k w = -((ξ k + ξ k) * (w * w)) := by
  have hq' : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 ≠ 0 := hq
  subst hw
  rw [Derivation.leibniz_inv]
  unfold qd
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hξ]
  fin_cases k <;> simp <;> field_simp

set_option maxHeartbeats 2000000 in
/-- **One body, the source**: `∇²(2χ_ij) = 4ξᵢξⱼ/q³`. -/
theorem one_source (ξ : Fin 3 → A) (w : A) (hw : w = (qd ξ)⁻¹) (hq : qd ξ ≠ 0)
    (hξ : ∀ i j, D i (ξ j) = if i = j then 1 else 0) (i j : Fin 3) :
    lap3 D (chiTwo ξ w i j) = 4 * (ξ i * ξ j) * (w * w * w) := by
  have hq' : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 ≠ 0 := hq
  have hq2 : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0 := by
    intro h; apply hq'; linear_combination h
  have dw := d_w D ξ w hw hq hξ
  unfold lap3 chiTwo qd
  fin_cases i <;> fin_cases j <;>
    simp [Derivation.leibniz, hξ, dw] <;>
    simp only [hw, qd] <;>
    field_simp <;>
    ring

/-- **One body, the trace**: `tr(2χ) = 2/q`. -/
theorem one_trace (ξ : Fin 3 → A) (w : A) (hw : w = (qd ξ)⁻¹) (hq : qd ξ ≠ 0) :
    chiTwo ξ w 0 0 + chiTwo ξ w 1 1 + chiTwo ξ w 2 2 = 2 * w := by
  have hq' : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 ≠ 0 := hq
  have hq2 : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0 := by
    intro h; apply hq'; linear_combination h
  unfold chiTwo
  simp only [hw, qd, ite_true]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- **One body, no mismatch**: twice the divergence is the slope of the trace. -/
theorem one_no_mismatch (ξ : Fin 3 → A) (w : A) (hw : w = (qd ξ)⁻¹) (hq : qd ξ ≠ 0)
    (hξ : ∀ i j, D i (ξ j) = if i = j then 1 else 0) (i : Fin 3) :
    2 * (D 0 (chiTwo ξ w i 0) + D 1 (chiTwo ξ w i 1) + D 2 (chiTwo ξ w i 2)) =
      D i (chiTwo ξ w 0 0 + chiTwo ξ w 1 1 + chiTwo ξ w 2 2) := by
  have hq' : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 ≠ 0 := hq
  have hq2 : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0 := by
    intro h; apply hq'; linear_combination h
  have dw := d_w D ξ w hw hq hξ
  unfold chiTwo qd
  fin_cases i <;>
    simp [Derivation.leibniz, hξ, dw] <;>
    simp only [hw, qd] <;>
    field_simp <;>
    ring

end One

end TopDown.Einstein.ClosedFormCount
