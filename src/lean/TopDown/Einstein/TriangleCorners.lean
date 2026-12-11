import TopDown.Einstein.ClosedFormCount

/-!
# The triangle's fact at all three corners, from coordinates (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-069
**Shows:**
- Formalises top-down statements including const_of_rel, triangle_three_corners.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.TriangleCorners

open TopDown.Einstein.ClosedFormCount

variable {A : Type*} [Field A] [CharZero A]

/-- A side whose coordinates do not change does not change. -/
theorem const_of_rel (D : Fin 3 → Derivation ℚ A A) (ζ : Fin 3 → A) (r : A) (hr : r ≠ 0)
    (hrel : r * r = ζ 0 * ζ 0 + ζ 1 * ζ 1 + ζ 2 * ζ 2) (hζ : ∀ i j, D i (ζ j) = 0) (i : Fin 3) :
    D i r = 0 := by
  have h := congrArg (D i) hrel
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hζ, mul_zero, add_zero] at h
  have h2 : (2 * r) * D i r = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hr)

/-- **The triangle's fact at all three corners.** -/
theorem triangle_three_corners (Dx Da Db : Fin 3 → Derivation ℚ A A) (ξ η : Fin 3 → A)
    (r1 r2 d ℓ : A) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (hd0 : d ≠ 0) (hS : r1 + r2 + d ≠ 0)
    (hxξ : ∀ i j, Dx i (ξ j) = if i = j then 1 else 0)
    (hxη : ∀ i j, Dx i (η j) = if i = j then 1 else 0)
    (haξ : ∀ i j, Da i (ξ j) = if i = j then -1 else 0) (haη : ∀ i j, Da i (η j) = 0)
    (hbξ : ∀ i j, Db i (ξ j) = 0) (hbη : ∀ i j, Db i (η j) = if i = j then -1 else 0)
    (hr1 : r1 * r1 = ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2)
    (hr2 : r2 * r2 = η 0 * η 0 + η 1 * η 1 + η 2 * η 2)
    (hd : d * d = (ξ 0 - η 0) * (ξ 0 - η 0) + (ξ 1 - η 1) * (ξ 1 - η 1) +
      (ξ 2 - η 2) * (ξ 2 - η 2))
    (hℓx : ∀ i, Dx i ℓ = (Dx i r1 + Dx i r2) / (r1 + r2 + d))
    (hℓa : ∀ i, Da i ℓ = (Da i r1 + Da i d) / (r1 + r2 + d))
    (hℓb : ∀ i, Db i ℓ = (Db i r2 + Db i d) / (r1 + r2 + d)) :
    lap3 Dx ℓ = 1 / (r1 * r2) ∧ lap3 Da ℓ = 1 / (r1 * d) ∧ lap3 Db ℓ = 1 / (r2 * d) := by
  refine ⟨?_, ?_, ?_⟩
  · -- the field point: sides r1, r2 meet there; d is opposite
    have f1 := dist_facts Dx ξ r1 h1 hxξ hr1
    have f2 := dist_facts Dx η r2 h2 hxη hr2
    have c := cos_fact Dx ξ η r1 r2 d h1 h2 f1.1 f2.1 hr1 hr2 hd
    have hdd : d * d = (fun j => ξ j - η j) 0 * (fun j => ξ j - η j) 0 +
        (fun j => ξ j - η j) 1 * (fun j => ξ j - η j) 1 +
        (fun j => ξ j - η j) 2 * (fun j => ξ j - η j) 2 := hd
    have dc := const_of_rel Dx (fun j => ξ j - η j) d hd0 hdd
      (fun i j => by simp only [map_sub, hxξ, hxη, sub_self])
    exact lap_log_perimeter Dx r1 r2 d ℓ h1 h2 hS f1.2.1 f2.2.1 c f1.2.2 f2.2.2 dc hℓx
  · -- the first body's place: sides r1, d meet there; r2 is opposite
    have hζ : ∀ i j, Da i ((fun j => -ξ j) j) = if i = j then 1 else 0 := fun i j => by
      simp only [map_neg, haξ]; split_ifs <;> simp
    have hζ' : ∀ i j, Da i ((fun j => η j - ξ j) j) = if i = j then 1 else 0 := fun i j => by
      simp only [map_sub, haξ, haη]; split_ifs <;> simp
    have hr1' : r1 * r1 = (fun j => -ξ j) 0 * (fun j => -ξ j) 0 +
        (fun j => -ξ j) 1 * (fun j => -ξ j) 1 + (fun j => -ξ j) 2 * (fun j => -ξ j) 2 := by
      simp only; linear_combination hr1
    have hd' : d * d = (fun j => η j - ξ j) 0 * (fun j => η j - ξ j) 0 +
        (fun j => η j - ξ j) 1 * (fun j => η j - ξ j) 1 +
        (fun j => η j - ξ j) 2 * (fun j => η j - ξ j) 2 := by
      simp only; linear_combination hd
    have f1 := dist_facts Da (fun j => -ξ j) r1 h1 hζ hr1'
    have f2 := dist_facts Da (fun j => η j - ξ j) d hd0 hζ' hd'
    have hr2' : r2 * r2 =
        ((fun j => -ξ j) 0 - (fun j => η j - ξ j) 0) * ((fun j => -ξ j) 0 - (fun j => η j - ξ j) 0) +
        ((fun j => -ξ j) 1 - (fun j => η j - ξ j) 1) * ((fun j => -ξ j) 1 - (fun j => η j - ξ j) 1) +
        ((fun j => -ξ j) 2 - (fun j => η j - ξ j) 2) * ((fun j => -ξ j) 2 - (fun j => η j - ξ j) 2) := by
      simp only; linear_combination hr2
    have c := cos_fact Da (fun j => -ξ j) (fun j => η j - ξ j) r1 d r2 h1 hd0 f1.1 f2.1 hr1' hd'
      hr2'
    have rc := const_of_rel Da η r2 h2 hr2 haη
    have hS' : r1 + d + r2 ≠ 0 := by rwa [add_right_comm]
    have hℓ' : ∀ i, Da i ℓ = (Da i r1 + Da i d) / (r1 + d + r2) := fun i => by
      rw [hℓa i, add_right_comm]
    exact lap_log_perimeter Da r1 d r2 ℓ h1 hd0 hS' f1.2.1 f2.2.1 c f1.2.2 f2.2.2 rc hℓ'
  · -- the second body's place: sides r2, d meet there; r1 is opposite
    have hζ : ∀ i j, Db i ((fun j => -η j) j) = if i = j then 1 else 0 := fun i j => by
      simp only [map_neg, hbη]; split_ifs <;> simp
    have hζ' : ∀ i j, Db i ((fun j => ξ j - η j) j) = if i = j then 1 else 0 := fun i j => by
      simp only [map_sub, hbξ, hbη]; split_ifs <;> simp
    have hr2' : r2 * r2 = (fun j => -η j) 0 * (fun j => -η j) 0 +
        (fun j => -η j) 1 * (fun j => -η j) 1 + (fun j => -η j) 2 * (fun j => -η j) 2 := by
      simp only; linear_combination hr2
    have hd' : d * d = (fun j => ξ j - η j) 0 * (fun j => ξ j - η j) 0 +
        (fun j => ξ j - η j) 1 * (fun j => ξ j - η j) 1 +
        (fun j => ξ j - η j) 2 * (fun j => ξ j - η j) 2 := hd
    have f1 := dist_facts Db (fun j => -η j) r2 h2 hζ hr2'
    have f2 := dist_facts Db (fun j => ξ j - η j) d hd0 hζ' hd'
    have hr1' : r1 * r1 =
        ((fun j => -η j) 0 - (fun j => ξ j - η j) 0) * ((fun j => -η j) 0 - (fun j => ξ j - η j) 0) +
        ((fun j => -η j) 1 - (fun j => ξ j - η j) 1) * ((fun j => -η j) 1 - (fun j => ξ j - η j) 1) +
        ((fun j => -η j) 2 - (fun j => ξ j - η j) 2) * ((fun j => -η j) 2 - (fun j => ξ j - η j) 2) := by
      simp only; linear_combination hr1
    have c := cos_fact Db (fun j => -η j) (fun j => ξ j - η j) r2 d r1 h2 hd0 f1.1 f2.1 hr2' hd'
      hr1'
    have rc := const_of_rel Db ξ r1 h1 hr1 hbξ
    have hS' : r2 + d + r1 ≠ 0 := by
      intro h; apply hS; linear_combination h
    have hℓ' : ∀ i, Db i ℓ = (Db i r2 + Db i d) / (r2 + d + r1) := fun i => by
      rw [hℓb i]; congr 1; ring
    exact lap_log_perimeter Db r2 d r1 ℓ h2 hd0 hS' f1.2.1 f2.2.1 c f1.2.2 f2.2.2 rc hℓ'

end TopDown.Einstein.TriangleCorners
