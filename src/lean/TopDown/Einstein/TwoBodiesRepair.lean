import TopDown.Einstein.ClosedFormCount
import TopDown.Einstein.TwoBodiesLetGo

/-!
# Two point bodies: the assembled count, its mismatch, and the repair (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-069
**Shows:**
- Formalises top-down statements including inv_slope, lap3_add, lap3_const_mul, inv_harmonic, two_source, two_mismatch.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.TwoBodiesRepair

open TopDown.Einstein.ClosedFormCount

variable {A : Type*} [Field A] [CharZero A]

/-- The slope of `1/r` from the slope of `r`. -/
theorem inv_slope (D : Fin 3 → Derivation ℚ A A) (ζ : Fin 3 → A) (r : A) (hr : r ≠ 0)
    (hs : ∀ i, D i r = ζ i / r) (i : Fin 3) :
    D i r⁻¹ = -(ζ i * r⁻¹ * (r⁻¹ * r⁻¹)) := by
  rw [Derivation.leibniz_inv, hs i]
  simp only [smul_eq_mul]
  field_simp

section

variable (Dx Da Db : Fin 3 → Derivation ℚ A A)

lemma lap3_add (D : Fin 3 → Derivation ℚ A A) (f g : A) :
    lap3 D (f + g) = lap3 D f + lap3 D g := by
  unfold lap3; simp only [map_add]; ring

lemma lap3_const_mul (D : Fin 3 → Derivation ℚ A A) (k f : A) (hk : ∀ i, D i k = 0) :
    lap3 D (k * f) = k * lap3 D f := by
  unfold lap3
  simp only [Derivation.leibniz, smul_eq_mul, hk, mul_zero, add_zero, map_add, map_zero]
  ring

/-- **`1/r` is harmonic** away from the body: from its slope `−ξᵢ·p·w` and `w = 1/(ξ·ξ)`. -/
theorem inv_harmonic (D : Fin 3 → Derivation ℚ A A) (ξ : Fin 3 → A) (w p : A)
    (hw : w = (qd ξ)⁻¹) (hq : qd ξ ≠ 0) (hξ : ∀ i j, D i (ξ j) = if i = j then 1 else 0)
    (hDp : ∀ i, D i p = -(ξ i * p * w)) : lap3 D p = 0 := by
  have hq' : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 ≠ 0 := hq
  have hq2 : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0 := by
    intro h; apply hq'; linear_combination h
  have dw := d_w D ξ w hw hq hξ
  unfold lap3
  simp only [hDp, map_neg, Derivation.leibniz, smul_eq_mul, hξ, dw]
  simp only [hw, qd]
  simp
  field_simp
  ring

/-- Twice the tensor count of two point bodies. -/
def twoX (ξ η : Fin 3 → A) (w1 w2 ℓ A1 A2 B1 B2 : A) (i j : Fin 3) : A :=
  A1 * B1 * chiTwo ξ w1 i j + A2 * B2 * chiTwo η w2 i j +
    ((A1 * B2 + A2 * B1) * chi Da Db ℓ i j + (A1 * B2 + A2 * B1) * chi Da Db ℓ i j)

/-- **The assembled count has the two tables' source.** -/
theorem two_source (ξ η : Fin 3 → A) (w1 w2 ℓ p q A1 A2 B1 B2 : A)
    (hξ : ∀ i j, Dx i (ξ j) = if i = j then 1 else 0)
    (hη : ∀ i j, Dx i (η j) = if i = j then 1 else 0)
    (hw1 : w1 = (qd ξ)⁻¹) (hq1 : qd ξ ≠ 0) (hw2 : w2 = (qd η)⁻¹) (hq2 : qd η ≠ 0)
    (hxa : ∀ i j f, Dx i (Da j f) = Da j (Dx i f))
    (hxb : ∀ i j f, Dx i (Db j f) = Db j (Dx i f))
    (hba : ∀ i j f, Db i (Da j f) = Da j (Db i f))
    (hL : lap3 Dx ℓ = p * q) (hpb : ∀ i, Db i p = 0) (hqa : ∀ i, Da i q = 0)
    (hpT : ∀ i, Dx i p + Da i p = 0) (hqT : ∀ i, Dx i q + Db i q = 0)
    (hDp : ∀ i, Dx i p = -(ξ i * p * w1)) (hDq : ∀ i, Dx i q = -(η i * q * w2))
    (hpw : p * p = w1) (hqw : q * q = w2)
    (hA1 : ∀ i, Dx i A1 = 0) (hA2 : ∀ i, Dx i A2 = 0) (hB1 : ∀ i, Dx i B1 = 0)
    (hB2 : ∀ i, Dx i B2 = 0) (i j : Fin 3) :
    lap3 Dx (twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 i j) =
      2 * (Dx i (A1 * p + A2 * q) * Dx j (B1 * p + B2 * q) +
        Dx j (A1 * p + A2 * q) * Dx i (B1 * p + B2 * q)) := by
  have k1 : ∀ k, Dx k (A1 * B1) = 0 := fun k => by simp [Derivation.leibniz, hA1, hB1]
  have k2 : ∀ k, Dx k (A2 * B2) = 0 := fun k => by simp [Derivation.leibniz, hA2, hB2]
  have k3 : ∀ k, Dx k (A1 * B2 + A2 * B1) = 0 := fun k => by
    simp [Derivation.leibniz, hA1, hA2, hB1, hB2]
  unfold twoX
  rw [lap3_add, lap3_add, lap3_add, lap3_const_mul Dx _ _ k1, lap3_const_mul Dx _ _ k2,
    lap3_const_mul Dx _ _ k3, one_source Dx ξ w1 hw1 hq1 hξ, one_source Dx η w2 hw2 hq2 hη,
    cross_source Dx Da Db hxa hxb hba ℓ p q hL hpb hqa hpT hqT]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hA1, hA2, hB1, hB2, mul_zero, add_zero,
    hDp, hDq]
  linear_combination (-4 * A1 * B1 * ξ i * ξ j * w1 * w1) * hpw +
    (-4 * A2 * B2 * η i * η j * w2 * w2) * hqw

/-- **The assembled count's mismatch is the potential of the forces** (doubled). -/
theorem two_mismatch (ξ η : Fin 3 → A) (w1 w2 ℓ p q e A1 A2 B1 B2 : A)
    (hξ : ∀ i j, Dx i (ξ j) = if i = j then 1 else 0)
    (hη : ∀ i j, Dx i (η j) = if i = j then 1 else 0)
    (hw1 : w1 = (qd ξ)⁻¹) (hq1 : qd ξ ≠ 0) (hw2 : w2 = (qd η)⁻¹) (hq2 : qd η ≠ 0)
    (hxa : ∀ i j f, Dx i (Da j f) = Da j (Dx i f))
    (hxb : ∀ i j f, Dx i (Db j f) = Db j (Dx i f))
    (hba : ∀ i j f, Db i (Da j f) = Da j (Db i f))
    (haa : ∀ i j f, Da i (Da j f) = Da j (Da i f))
    (hbb : ∀ i j f, Db i (Db j f) = Db j (Db i f))
    (hT : ∀ i, Dx i ℓ = -(Da i ℓ + Db i ℓ))
    (hLa : lap3 Da ℓ = p * e) (hLb : lap3 Db ℓ = q * e)
    (hpb : ∀ i, Db i p = 0) (hqa : ∀ i, Da i q = 0) (heT : ∀ i, Da i e + Db i e = 0)
    (hA1 : ∀ i, Dx i A1 = 0) (hA2 : ∀ i, Dx i A2 = 0) (hB1 : ∀ i, Dx i B1 = 0)
    (hB2 : ∀ i, Dx i B2 = 0) (i : Fin 3) :
    2 * (Dx 0 (twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 i 0) +
          Dx 1 (twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 i 1) +
          Dx 2 (twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 i 2)) -
        Dx i (twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 0 0 + twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 1 1 +
          twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 2 2) =
      -(4 * (A1 * B2 + A2 * B1) * ((p - q) * Db i e)) := by
  have m1 := one_no_mismatch Dx ξ w1 hw1 hq1 hξ i
  have m2 := one_no_mismatch Dx η w2 hw2 hq2 hη i
  have m3 := mismatch_closed Dx Da Db hxa hxb hba haa hbb ℓ p q e hT hLa hLb hpb hqa heT i
  unfold twoX
  simp only [map_add] at m1 m2 m3 ⊢
  simp only [Derivation.leibniz, smul_eq_mul, map_add, hA1, hA2, hB1, hB2, mul_zero, add_zero,
    zero_add]
  linear_combination (A1 * B1) * m1 + (A2 * B2) * m2 + (2 * (A1 * B2 + A2 * B1)) * m3

/-- The repair's bracket for `H = 4uv·δ − 16χ` plus twice the cross term (the left side of
`TwoBodiesLetGo.repair_with_mismatch`). -/
def bracketPlusCross {B : Type*} [CommRing B] (D : Fin 3 → Derivation ℤ B B) (u v : B)
    (χ : Fin 3 → Fin 3 → B) (i j : Fin 3) : B :=
  4 * D i (D j (u * v))
    - 8 * ((D 0 (D i (χ j 0)) + D 1 (D i (χ j 1)) + D 2 (D i (χ j 2)))
        + (D 0 (D j (χ i 0)) + D 1 (D j (χ i 1)) + D 2 (D j (χ i 2))))
    - 2 * TopDown.Einstein.RulerRepair.dl i j * TopDown.Einstein.RulerRepair.lap D (u * v) + 8 * TopDown.Einstein.RulerRepair.lap D (χ i j)
    - 6 * D i (D j (u * v)) + 8 * D i (D j (χ 0 0 + χ 1 1 + χ 2 2))
    + 2 * (u * D i (D j v) + v * D i (D j u) - 3 * (D i u * D j v + D j u * D i v)
        + 2 * TopDown.Einstein.RulerRepair.dl i j * TopDown.Einstein.SixEquationsLeftover.dot3 D u v)

set_option maxHeartbeats 4000000 in
/-- **Two point bodies, the repair.** For the assembled count `χ = X/2` of two point bodies of
any strengths, the bracket plus twice the cross term is `−4·(DᵢRⱼ + DⱼRᵢ)` with
`R = −2c·(p − q)·∂_b(1/d)`, the potential of Newton's less Coulomb's forces. `D'` is the
slopes `Dx` read in `TwoBodiesLetGo`'s setting (`hD'`: they agree on every element). -/
theorem two_bodies_repair (ξ η : Fin 3 → A) (w1 w2 ℓ p q e A1 A2 B1 B2 : A)
    (hξ : ∀ i j, Dx i (ξ j) = if i = j then 1 else 0)
    (hη : ∀ i j, Dx i (η j) = if i = j then 1 else 0)
    (hw1 : w1 = (qd ξ)⁻¹) (hq1 : qd ξ ≠ 0) (hw2 : w2 = (qd η)⁻¹) (hq2 : qd η ≠ 0)
    (hxx : ∀ i j f, Dx i (Dx j f) = Dx j (Dx i f))
    (hxa : ∀ i j f, Dx i (Da j f) = Da j (Dx i f))
    (hxb : ∀ i j f, Dx i (Db j f) = Db j (Dx i f))
    (hba : ∀ i j f, Db i (Da j f) = Da j (Db i f))
    (haa : ∀ i j f, Da i (Da j f) = Da j (Da i f))
    (hbb : ∀ i j f, Db i (Db j f) = Db j (Db i f))
    (hT : ∀ i, Dx i ℓ = -(Da i ℓ + Db i ℓ))
    (hL : lap3 Dx ℓ = p * q) (hLa : lap3 Da ℓ = p * e) (hLb : lap3 Db ℓ = q * e)
    (hpb : ∀ i, Db i p = 0) (hqa : ∀ i, Da i q = 0)
    (hpT : ∀ i, Dx i p + Da i p = 0) (hqT : ∀ i, Dx i q + Db i q = 0)
    (heT : ∀ i, Da i e + Db i e = 0)
    (hDp : ∀ i, Dx i p = -(ξ i * p * w1)) (hDq : ∀ i, Dx i q = -(η i * q * w2))
    (hpw : p * p = w1) (hqw : q * q = w2)
    (hp0 : lap3 Dx p = 0) (hq0 : lap3 Dx q = 0)
    (hA1 : ∀ i, Dx i A1 = 0) (hA2 : ∀ i, Dx i A2 = 0) (hB1 : ∀ i, Dx i B1 = 0)
    (hB2 : ∀ i, Dx i B2 = 0) (D' : Fin 3 → Derivation ℤ A A) (hD' : ∀ k f, D' k f = Dx k f)
    (i j : Fin 3) :
    bracketPlusCross D' (A1 * p + A2 * q) (B1 * p + B2 * q)
        (fun a b => (2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a b) i j =
      -(4 * (D' i (-(2 * (A1 * B2 + A2 * B1) * ((p - q) * Db j e))) +
        D' j (-(2 * (A1 * B2 + A2 * B1) * ((p - q) * Db i e))))) := by
  have d2 : ∀ k, Dx k (2 : A) = 0 := fun k => by
    have h : (2 : A) = algebraMap ℚ A 2 := by simp
    rw [h]; exact (Dx k).map_algebraMap 2
  have dh : ∀ k, Dx k ((2 : A)⁻¹) = 0 := fun k => by
    rw [Derivation.leibniz_inv, d2]; simp
  have h2 : (2 : A) ≠ 0 := two_ne_zero
  have src := two_source Dx Da Db ξ η w1 w2 ℓ p q A1 A2 B1 B2 hξ hη hw1 hq1 hw2 hq2 hxa hxb hba
    hL hpb hqa hpT hqT hDp hDq hpw hqw hA1 hA2 hB1 hB2
  have mis := two_mismatch Dx Da Db ξ η w1 w2 ℓ p q e A1 A2 B1 B2 hξ hη hw1 hq1 hw2 hq2 hxa hxb
    hba haa hbb hT hLa hLb hpb hqa heT hA1 hA2 hB1 hB2
  have hu : TopDown.Einstein.RulerRepair.lap D' (A1 * p + A2 * q) = 0 := by
    have := lap3_add Dx (A1 * p) (A2 * q)
    rw [lap3_const_mul Dx _ _ hA1, lap3_const_mul Dx _ _ hA2, hp0, hq0] at this
    simpa [TopDown.Einstein.RulerRepair.lap, lap3, hD'] using this
  have hv : TopDown.Einstein.RulerRepair.lap D' (B1 * p + B2 * q) = 0 := by
    have := lap3_add Dx (B1 * p) (B2 * q)
    rw [lap3_const_mul Dx _ _ hB1, lap3_const_mul Dx _ _ hB2, hp0, hq0] at this
    simpa [TopDown.Einstein.RulerRepair.lap, lap3, hD'] using this
  have hDD : ∀ a b x, D' a (D' b x) = D' b (D' a x) := fun a b x => by
    simp only [hD']; exact hxx a b x
  have hlap : ∀ a b, TopDown.Einstein.RulerRepair.lap D'
      ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a b) =
      D' a (A1 * p + A2 * q) * D' b (B1 * p + B2 * q) +
        D' b (A1 * p + A2 * q) * D' a (B1 * p + B2 * q) := by
    intro a b
    have s := src a b
    have e : lap3 Dx ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a b) =
        (2 : A)⁻¹ * lap3 Dx (twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a b) :=
      lap3_const_mul Dx _ _ dh
    have e' : TopDown.Einstein.RulerRepair.lap D'
        ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a b) =
        lap3 Dx ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a b) := by
      unfold TopDown.Einstein.RulerRepair.lap lap3; simp only [hD']
    rw [e', e, s]
    simp only [hD']
    field_simp
  have hdiv : ∀ a,
      (D' 0 ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a 0) +
          D' 1 ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a 1) +
          D' 2 ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a 2)) +
        (D' 0 ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a 0) +
          D' 1 ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a 1) +
          D' 2 ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a 2)) =
      D' a ((2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 0 0 +
          (2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 1 1 +
          (2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 2 2) +
        -(2 * (A1 * B2 + A2 * B1) * ((p - q) * Db a e)) := by
    intro a
    have m := mis a
    have c : ∀ k x, D' k ((2 : A)⁻¹ * x) = (2 : A)⁻¹ * Dx k x := fun k x => by
      rw [hD', Derivation.leibniz, dh]; simp
    simp only [map_add, c]
    simp only [map_add] at m
    field_simp
    linear_combination m
  have key := TopDown.Einstein.TwoBodiesLetGo.repair_with_mismatch D' hDD (A1 * p + A2 * q) (B1 * p + B2 * q)
    (fun a b => (2 : A)⁻¹ * twoX Da Db ξ η w1 w2 ℓ A1 A2 B1 B2 a b)
    (fun k => -(2 * (A1 * B2 + A2 * B1) * ((p - q) * Db k e))) hu hv hlap hdiv i j
  unfold bracketPlusCross
  linear_combination key

end

end TopDown.Einstein.TwoBodiesRepair
