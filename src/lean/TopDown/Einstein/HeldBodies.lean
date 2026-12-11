import TopDown.Einstein.ClosedFormCount
import TopDown.Einstein.TwoBodiesLetGo

/-!
# Held bodies: the line between them (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-070
**Shows:**
- Formalises top-down statements including rod_harmonic, rod_axis, d_hold_coeff, lap_hold, held_closes.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.HeldBodies

open TopDown.Einstein.ClosedFormCount

section Rod

variable {A : Type*} [Field A] [CharZero A] (D : Fin 3 → Derivation ℚ A A)

/-- **The line's potential is harmonic off the line.** -/
theorem rod_harmonic (r1 r2 d ℓp ℓm : A) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0)
    (hSp : r1 + r2 + d ≠ 0) (hSm : r1 + r2 - d ≠ 0) (hg1 : gdot D r1 r1 = 1)
    (hg2 : gdot D r2 r2 = 1) (hcos : 2 * r1 * r2 * gdot D r1 r2 = r1 ^ 2 + r2 ^ 2 - d ^ 2)
    (hl1 : lap3 D r1 = 2 / r1) (hl2 : lap3 D r2 = 2 / r2) (hd : ∀ i, D i d = 0)
    (hℓp : ∀ i, D i ℓp = (D i r1 + D i r2) / (r1 + r2 + d))
    (hℓm : ∀ i, D i ℓm = (D i r1 + D i r2) / (r1 + r2 - d)) :
    lap3 D (ℓp - ℓm) = 0 := by
  have a := lap_log_perimeter D r1 r2 d ℓp h1 h2 hSp hg1 hg2 hcos hl1 hl2 hd hℓp
  have hSm' : r1 + r2 + -d ≠ 0 := by rwa [← sub_eq_add_neg]
  have hcos' : 2 * r1 * r2 * gdot D r1 r2 = r1 ^ 2 + r2 ^ 2 - (-d) ^ 2 := by
    rw [hcos]; ring
  have hd' : ∀ i, D i (-d) = 0 := fun i => by rw [map_neg, hd, neg_zero]
  have hℓm' : ∀ i, D i ℓm = (D i r1 + D i r2) / (r1 + r2 + -d) := fun i => by
    rw [hℓm i, sub_eq_add_neg]
  have b := lap_log_perimeter D r1 r2 (-d) ℓm h1 h2 hSm' hg1 hg2 hcos' hl1 hl2 hd' hℓm'
  have e : lap3 D (ℓp - ℓm) = lap3 D ℓp - lap3 D ℓm := by
    unfold lap3; simp only [map_sub]; ring
  rw [e, a, b]; ring

set_option maxHeartbeats 1000000 in
/-- **The line's potential slopes along the line by `1/r₂ − 1/r₁`.** `ξ = x − a`, `η = x − b`,
`n = (η − ξ)/d`. -/
theorem rod_axis (ξ η : Fin 3 → A) (r1 r2 d ℓp ℓm : A) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0)
    (hd0 : d ≠ 0) (hSp : r1 + r2 + d ≠ 0) (hSm : r1 + r2 - d ≠ 0)
    (hs1 : ∀ i, D i r1 = ξ i / r1) (hs2 : ∀ i, D i r2 = η i / r2)
    (hr1 : r1 * r1 = ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2)
    (hr2 : r2 * r2 = η 0 * η 0 + η 1 * η 1 + η 2 * η 2)
    (hd : d * d = (ξ 0 - η 0) * (ξ 0 - η 0) + (ξ 1 - η 1) * (ξ 1 - η 1) +
      (ξ 2 - η 2) * (ξ 2 - η 2))
    (hℓp : ∀ i, D i ℓp = (D i r1 + D i r2) / (r1 + r2 + d))
    (hℓm : ∀ i, D i ℓm = (D i r1 + D i r2) / (r1 + r2 - d)) :
    (η 0 - ξ 0) / d * D 0 (ℓp - ℓm) + (η 1 - ξ 1) / d * D 1 (ℓp - ℓm) +
        (η 2 - ξ 2) / d * D 2 (ℓp - ℓm) = 1 / r2 - 1 / r1 := by
  have hP : ξ 0 * η 0 + ξ 1 * η 1 + ξ 2 * η 2 = (r1 * r1 + r2 * r2 - d * d) / 2 := by
    rw [eq_div_iff two_ne_zero]; linear_combination -hr1 - hr2 + hd
  have key : (η 0 - ξ 0) / d * D 0 (ℓp - ℓm) + (η 1 - ξ 1) / d * D 1 (ℓp - ℓm) +
      (η 2 - ξ 2) / d * D 2 (ℓp - ℓm) =
      (((ξ 0 * η 0 + ξ 1 * η 1 + ξ 2 * η 2) - (ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2)) / r1 +
        ((η 0 * η 0 + η 1 * η 1 + η 2 * η 2) - (ξ 0 * η 0 + ξ 1 * η 1 + ξ 2 * η 2)) / r2) / d *
        (1 / (r1 + r2 + d) - 1 / (r1 + r2 - d)) := by
    simp only [map_sub, hℓp, hℓm, hs1, hs2]
    field_simp
    ring
  rw [key, hP, ← hr1, ← hr2]
  field_simp
  ring

end Rod

section Hold

open TopDown.Einstein.RulerRepair TopDown.Einstein.SixEquationsLeftover

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- The piece that holds: `H_ij = k·(δ_ij − nᵢnⱼ)·Λ`. -/
def hold (k Λ : A) (n : Fin 3 → A) (i j : Fin 3) : A := k * (dl i j - n i * n j) * Λ

lemma d_hold_coeff (k : A) (n : Fin 3 → A) (hk : ∀ a, D a k = 0) (hn : ∀ a i, D a (n i) = 0)
    (a i j : Fin 3) : D a (k * (dl i j - n i * n j)) = 0 := by
  unfold dl
  split_ifs <;> simp [Derivation.leibniz, hk, hn]

lemma lap_hold (k Λ : A) (n : Fin 3 → A) (hk : ∀ a, D a k = 0) (hn : ∀ a i, D a (n i) = 0)
    (hΛ : RulerRepair.lap D Λ = 0) (i j : Fin 3) : RulerRepair.lap D (hold k Λ n i j) = 0 := by
  have c := d_hold_coeff D k n hk hn
  unfold RulerRepair.lap at hΛ ⊢
  unfold hold
  simp only [Derivation.leibniz, smul_eq_mul, c, mul_zero, add_zero, map_add, map_zero]
  linear_combination (k * (dl i j - n i * n j)) * hΛ

/-- **Held bodies: the count plus the line's piece closes the six.** -/
theorem held_closes (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A)
    (χ : Fin 3 → Fin 3 → A) (n : Fin 3 → A) (k Λ p q : A) (hu : RulerRepair.lap D u = 0)
    (hv : RulerRepair.lap D v = 0)
    (hlap : ∀ i j, RulerRepair.lap D (χ i j) = D i u * D j v + D j u * D i v)
    (hdiv : ∀ i, (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2))
        + (D 0 (χ i 0) + D 1 (χ i 1) + D 2 (χ i 2)) =
          D i (χ 0 0 + χ 1 1 + χ 2 2) + -(2 * k * n i * (p - q)))
    (hk : ∀ a, D a k = 0) (hn : ∀ a i, D a (n i) = 0)
    (hunit : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1) (hΛ : RulerRepair.lap D Λ = 0)
    (haxis : n 0 * D 0 Λ + n 1 * D 1 Λ + n 2 * D 2 Λ = q - p) (i j : Fin 3) :
    4 * D i (D j (u * v))
      - 8 * ((D 0 (D i (χ j 0 + hold k Λ n j 0)) + D 1 (D i (χ j 1 + hold k Λ n j 1)) +
            D 2 (D i (χ j 2 + hold k Λ n j 2)))
          + (D 0 (D j (χ i 0 + hold k Λ n i 0)) + D 1 (D j (χ i 1 + hold k Λ n i 1)) +
            D 2 (D j (χ i 2 + hold k Λ n i 2))))
      - 2 * dl i j * RulerRepair.lap D (u * v) + 8 * RulerRepair.lap D (χ i j + hold k Λ n i j)
      - 6 * D i (D j (u * v))
      + 8 * D i (D j ((χ 0 0 + hold k Λ n 0 0) + (χ 1 1 + hold k Λ n 1 1) +
          (χ 2 2 + hold k Λ n 2 2)))
      + 2 * (u * D i (D j v) + v * D i (D j u) - 3 * (D i u * D j v + D j u * D i v)
          + 2 * dl i j * dot3 D u v) = 0 := by
  have c := d_hold_coeff D k n hk hn
  have hlap' : ∀ a b, RulerRepair.lap D (χ a b + hold k Λ n a b) =
      D a u * D b v + D b u * D a v := fun a b => by
    rw [RulerRepair.lap_add, hlap, lap_hold D k Λ n hk hn hΛ, add_zero]
  have hdiv' : ∀ a, (D 0 (χ a 0 + hold k Λ n a 0) + D 1 (χ a 1 + hold k Λ n a 1) +
        D 2 (χ a 2 + hold k Λ n a 2))
      + (D 0 (χ a 0 + hold k Λ n a 0) + D 1 (χ a 1 + hold k Λ n a 1) +
        D 2 (χ a 2 + hold k Λ n a 2)) =
      D a ((χ 0 0 + hold k Λ n 0 0) + (χ 1 1 + hold k Λ n 1 1) + (χ 2 2 + hold k Λ n 2 2)) +
        (fun _ : Fin 3 => (0 : A)) a := by
    intro a
    have h := hdiv a
    unfold hold
    simp only [map_add, Derivation.leibniz, smul_eq_mul, c, mul_zero, add_zero]
    fin_cases a
    · simp [dl] at h ⊢
      linear_combination h + (-2 * k * n 0) * haxis + (k * D 0 Λ) * hunit
    · simp [dl] at h ⊢
      linear_combination h + (-2 * k * n 1) * haxis + (k * D 1 Λ) * hunit
    · simp [dl] at h ⊢
      linear_combination h + (-2 * k * n 2) * haxis + (k * D 2 Λ) * hunit
  have key := TopDown.Einstein.TwoBodiesLetGo.repair_with_mismatch D hD u v (fun a b => χ a b + hold k Λ n a b)
    (fun _ => 0) hu hv hlap' hdiv' i j
  simp only [map_zero, add_zero, mul_zero, neg_zero] at key
  linear_combination key

end Hold

end TopDown.Einstein.HeldBodies
