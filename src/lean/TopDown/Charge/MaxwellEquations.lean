import Mathlib
import TopDown.Einstein.LinearisedEinstein

/-!
# Maxwell's equations from potentials, and the potentials from the two tables (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-023, MAT-027
**Shows:**
- Formalises top-down statements including Ds_zero, Ds_one, Ds_two, box_D, no_monopoles, faraday.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Charge.MaxwellEquations

open TopDown.Einstein.LinearisedEinstein

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- The space derivations: component `i` of a space vector goes with the direction `i + 1`. -/
def Ds (i : Fin 3) : Derivation ℤ A A := D i.succ

/-- The divergence of a space vector. -/
def div (V : Fin 3 → A) : A := D 1 (V 0) + D 2 (V 1) + D 3 (V 2)

/-- The curl of a space vector. -/
def curl (V : Fin 3 → A) : Fin 3 → A :=
  ![D 2 (V 2) - D 3 (V 1), D 3 (V 0) - D 1 (V 2), D 1 (V 1) - D 2 (V 0)]

/-- The electric field of the potentials: `E i = −D(i+1) Φ − D₀ (Av i)`. -/
def E (Φ : A) (Av : Fin 3 → A) (i : Fin 3) : A := -(Ds D i Φ) - D 0 (Av i)

/-- The magnetic field of the vector potential: its curl. -/
def B (Av : Fin 3 → A) : Fin 3 → A := curl D Av

theorem Ds_zero : Ds D (0 : Fin 3) = D 1 := rfl
theorem Ds_one : Ds D (1 : Fin 3) = D 2 := rfl
theorem Ds_two : Ds D (2 : Fin 3) = D 3 := rfl

/-- The d'Alembertian commutes with each derivation. -/
theorem box_D (hD : ∀ a b x, D a (D b x) = D b (D a x)) (l : Fin 4) (x : A) :
    box D (D l x) = D l (box D x) := by
  unfold box S4
  simp only [map_add, map_neg]
  rw [hD 0 l, hD 1 l, hD 2 l, hD 3 l, hD 0 l (D 0 x), hD 1 l (D 1 x), hD 2 l (D 2 x),
    hD 3 l (D 3 x)]

/-- **No magnetic monopoles.** The divergence of `B` vanishes. -/
theorem no_monopoles (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Av : Fin 3 → A) :
    div D (B D Av) = 0 := by
  simp only [div, B, curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_sub]
  rw [hD 1 2, hD 1 3, hD 2 3]
  ring

/-- **Faraday's law.** The curl of `E` is minus the time change of `B`, each component. -/
theorem faraday (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ : A) (Av : Fin 3 → A)
    (i : Fin 3) : curl D (E D Φ Av) i = -(D 0 (B D Av i)) := by
  fin_cases i <;>
  simp [curl, E, B, Ds, map_sub, map_neg, hD 0 1, hD 0 2, hD 0 3, hD 1 2, hD 1 3, hD 2 3]

/-- **Gauss's law.** With `box Φ = −ρ` and the gauge condition, `div E = ρ`. -/
theorem gauss (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ ρ : A) (Av : Fin 3 → A)
    (hΦ : box D Φ = -ρ) (hg : D 0 Φ + div D Av = 0) :
    div D (E D Φ Av) = ρ := by
  have g0 := congrArg (D 0) hg
  simp only [div, map_add, map_zero, hD 0 1, hD 0 2, hD 0 3] at g0
  unfold box S4 at hΦ
  simp only at hΦ
  simp only [div, E, Ds, map_sub, map_neg]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
  linear_combination (-1 : A) * hΦ - g0

/-- **The Ampère–Maxwell law.** With `box (Av i) = −J i` and the gauge condition,
`curl B − D₀ E = J`, each component. -/
theorem ampere_maxwell (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ : A) (Av J : Fin 3 → A)
    (hA : ∀ i, box D (Av i) = -(J i)) (hg : D 0 Φ + div D Av = 0) (i : Fin 3) :
    curl D (B D Av) i - D 0 (E D Φ Av i) = J i := by
  have g1 := congrArg (D 1) hg
  have g2 := congrArg (D 2) hg
  have g3 := congrArg (D 3) hg
  have h0 := hA 0
  have h1 := hA 1
  have h2 := hA 2
  simp only [div, map_add, map_zero] at g1 g2 g3
  unfold box S4 at h0 h1 h2
  fin_cases i <;>
  simp [curl, E, B, Ds, map_sub, map_neg, hD 0 1, hD 0 2, hD 0 3, hD 1 2, hD 1 3, hD 2 3]
    at g1 g2 g3 ⊢
  · linear_combination g1 - h0
  · linear_combination g2 - h1
  · linear_combination g3 - h2

/-- **The gauge condition's d'Alembertian.** For potentials obeying the rule (no gauge
condition assumed), `box (D₀ Φ + div Av) = −(D₀ ρ + div J)`. -/
theorem box_gauge (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ ρ : A) (Av J : Fin 3 → A)
    (hΦ : box D Φ = -ρ) (hA : ∀ i, box D (Av i) = -(J i)) :
    box D (D 0 Φ + div D Av) = -(D 0 ρ + div D J) := by
  simp only [div, box_add, box_D D hD, hΦ, hA, map_neg]
  ring

/-- **Charge is conserved.** With the rule and the gauge condition, `D₀ ρ + div J = 0`. -/
theorem charge_conserved (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ ρ : A)
    (Av J : Fin 3 → A) (hΦ : box D Φ = -ρ) (hA : ∀ i, box D (Av i) = -(J i))
    (hg : D 0 Φ + div D Av = 0) : D 0 ρ + div D J = 0 := by
  have h := box_gauge D hD Φ ρ Av J hΦ hA
  rw [hg] at h
  have z : box D (0 : A) = 0 := by simp [box, S4]
  rw [z] at h
  linear_combination h

/-- **Conserved sources keep the gauge.** If `D₀ ρ + div J = 0`, the gauge condition's left
side has `box = 0`. -/
theorem gauge_from_conservation (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ ρ : A)
    (Av J : Fin 3 → A) (hΦ : box D Φ = -ρ) (hA : ∀ i, box D (Av i) = -(J i))
    (hc : D 0 ρ + div D J = 0) : box D (D 0 Φ + div D Av) = 0 := by
  rw [box_gauge D hD Φ ρ Av J hΦ hA, hc, neg_zero]

/-- The d'Alembertian of `E`: `box (E i) = D(i+1) ρ + D₀ (J i)`. -/
theorem box_E (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ ρ : A) (Av J : Fin 3 → A)
    (hΦ : box D Φ = -ρ) (hA : ∀ i, box D (Av i) = -(J i)) (i : Fin 3) :
    box D (E D Φ Av i) = Ds D i ρ + D 0 (J i) := by
  simp only [E, Ds, box_sub, box_neg, box_D D hD, hΦ, hA, map_neg]
  ring

/-- The d'Alembertian of `B`: `box (B i) = −(curl J) i`. -/
theorem box_B (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Av J : Fin 3 → A)
    (hA : ∀ i, box D (Av i) = -(J i)) (i : Fin 3) :
    box D (B D Av i) = -(curl D J i) := by
  fin_cases i <;>
  simp [B, curl, box_sub, box_D D hD, hA, map_neg] <;> ring

/-- **Light.** Where there are no sources, each component of `E` and of `B` has `box = 0`. -/
theorem waves (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ : A) (Av : Fin 3 → A)
    (hΦ : box D Φ = 0) (hA : ∀ i, box D (Av i) = 0) (i : Fin 3) :
    box D (E D Φ Av i) = 0 ∧ box D (B D Av i) = 0 := by
  have hΦ' : box D Φ = -0 := by rw [hΦ, neg_zero]
  have hA' : ∀ i, box D (Av i) = -((fun _ => (0 : A)) i) := fun i => by rw [hA i, neg_zero]
  refine ⟨?_, ?_⟩
  · rw [box_E D hD Φ 0 Av (fun _ => 0) hΦ' hA' i]; simp
  · rw [box_B D hD Av (fun _ => 0) hA' i]; fin_cases i <;> simp [curl]

/-- **Gauge freedom, electric field.** `Φ ↦ Φ − D₀ χ`, `Av i ↦ Av i + D(i+1) χ` leaves `E`
unchanged. -/
theorem gauge_freedom_E (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Φ χ : A) (Av : Fin 3 → A)
    (i : Fin 3) : E D (Φ - D 0 χ) (fun j => Av j + Ds D j χ) i = E D Φ Av i := by
  simp only [E, Ds, map_sub, map_add]
  rw [hD i.succ 0]
  ring

/-- **Gauge freedom, magnetic field.** The same change leaves `B` unchanged. -/
theorem gauge_freedom_B (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Av : Fin 3 → A) (χ : A)
    (i : Fin 3) : B D (fun j => Av j + Ds D j χ) i = B D Av i := by
  fin_cases i <;> simp [B, curl, Ds, map_add, hD 1 2, hD 1 3, hD 2 3]

section Tables

variable (Up Um σp σm : A) (Fp Fm jp jm : Fin 3 → A)

/-- **The difference of the two tables obeys the rule.** Its sources are the differences of
the tables' sources, and it meets the gauge condition. -/
theorem difference_rule
    (hUp : box D Up = -σp) (hUm : box D Um = -σm)
    (hFp : ∀ i, box D (Fp i) = -(jp i)) (hFm : ∀ i, box D (Fm i) = -(jm i))
    (hgp : D 0 Up + div D Fp = 0) (hgm : D 0 Um + div D Fm = 0) :
    box D (Up - Um) = -(σp - σm) ∧ (∀ i, box D (Fp i - Fm i) = -(jp i - jm i))
      ∧ D 0 (Up - Um) + div D (fun i => Fp i - Fm i) = 0 := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [box_sub, hUp, hUm]; ring
  · rw [box_sub, hFp, hFm]; ring
  · simp only [div, map_sub] at hgp hgm ⊢
    linear_combination hgp - hgm

/-- **The difference is Maxwell's.** `Φ := U₊ − U₋`, `Av := F₊ − F₋` satisfy all hypotheses
of Part 1 with `ρ = σ₊ − σ₋` and `J = j₊ − j₋` (the same as `difference_rule`, named for use). -/
theorem difference_is_maxwell
    (hUp : box D Up = -σp) (hUm : box D Um = -σm)
    (hFp : ∀ i, box D (Fp i) = -(jp i)) (hFm : ∀ i, box D (Fm i) = -(jm i))
    (hgp : D 0 Up + div D Fp = 0) (hgm : D 0 Um + div D Fm = 0) :
    box D (Up - Um) = -(σp - σm) ∧ (∀ i, box D (Fp i - Fm i) = -(jp i - jm i))
      ∧ D 0 (Up - Um) + div D (fun i => Fp i - Fm i) = 0 :=
  difference_rule D Up Um σp σm Fp Fm jp jm hUp hUm hFp hFm hgp hgm

variable (hD : ∀ a b x, D a (D b x) = D b (D a x))
  (hUp : box D Up = -σp) (hUm : box D Um = -σm)
  (hFp : ∀ i, box D (Fp i) = -(jp i)) (hFm : ∀ i, box D (Fm i) = -(jm i))
  (hgp : D 0 Up + div D Fp = 0) (hgm : D 0 Um + div D Fm = 0)

include hD hUp hUm hFp hFm hgp hgm

/-- **Gauss for the difference.** The field of the difference has divergence `σ₊ − σ₋`. -/
theorem difference_gauss :
    div D (E D (Up - Um) (fun i => Fp i - Fm i)) = σp - σm :=
  let h := difference_rule D Up Um σp σm Fp Fm jp jm hUp hUm hFp hFm hgp hgm
  gauss D hD _ _ _ h.1 h.2.2

/-- **Ampère–Maxwell for the difference.** `curl B − D₀ E = j₊ − j₋`, each component. -/
theorem difference_ampere_maxwell (i : Fin 3) :
    curl D (B D (fun i => Fp i - Fm i)) i - D 0 (E D (Up - Um) (fun i => Fp i - Fm i) i)
      = jp i - jm i :=
  let h := difference_rule D Up Um σp σm Fp Fm jp jm hUp hUm hFp hFm hgp hgm
  ampere_maxwell D hD _ _ (fun i => jp i - jm i) h.2.1 h.2.2 i

/-- **Charge conservation for the difference.** `D₀(σ₊ − σ₋) + div(j₊ − j₋) = 0`. -/
theorem difference_charge_conserved :
    D 0 (σp - σm) + div D (fun i => jp i - jm i) = 0 :=
  let h := difference_rule D Up Um σp σm Fp Fm jp jm hUp hUm hFp hFm hgp hgm
  charge_conserved D hD _ _ _ (fun i => jp i - jm i) h.1 h.2.1 h.2.2

omit hUp hUm hFp hFm hgp hgm in
/-- **No monopoles for the difference.** -/
theorem difference_no_monopoles : div D (B D (fun i => Fp i - Fm i)) = 0 :=
  no_monopoles D hD _

omit hUp hUm hFp hFm hgp hgm in
/-- **Faraday for the difference.** -/
theorem difference_faraday (i : Fin 3) :
    curl D (E D (Up - Um) (fun i => Fp i - Fm i)) i = -(D 0 (B D (fun i => Fp i - Fm i) i)) :=
  faraday D hD _ _ i

omit hgp hgm in
/-- **Light for the difference.** Where both tables have the same sources (`σ₊ = σ₋`,
`j₊ = j₋`), each component of the difference's `E` and `B` has `box = 0`. -/
theorem difference_waves (hσ : σp = σm) (hj : ∀ i, jp i = jm i) (i : Fin 3) :
    box D (E D (Up - Um) (fun i => Fp i - Fm i) i) = 0
      ∧ box D (B D (fun i => Fp i - Fm i) i) = 0 := by
  refine waves D hD _ _ ?_ ?_ i
  · rw [box_sub, hUp, hUm, hσ, sub_self]
  · intro k; rw [box_sub, hFp, hFm, hj k, sub_self]

omit hD in
/-- **The sum is the gravity side.** The sum of the tables obeys the same rule with the summed
sources, and the gauge condition. -/
theorem sum_is_gravity_side :
    box D (Up + Um) = -(σp + σm) ∧ (∀ i, box D (Fp i + Fm i) = -(jp i + jm i))
      ∧ D 0 (Up + Um) + div D (fun i => Fp i + Fm i) = 0 := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [box_add, hUp, hUm]; ring
  · rw [box_add, hFp, hFm]; ring
  · simp only [div, map_add] at hgp hgm ⊢
    linear_combination hgp + hgm

end Tables

/-- **A neutral body has no field.** If the two tables have the same potentials, the
difference has `E = 0` and `B = 0`. -/
theorem neutral_has_no_field (Up Um : A) (Fp Fm : Fin 3 → A) (hU : Up = Um)
    (hF : ∀ i, Fp i = Fm i) (i : Fin 3) :
    E D (Up - Um) (fun i => Fp i - Fm i) i = 0 ∧ B D (fun i => Fp i - Fm i) i = 0 := by
  have z : (fun i => Fp i - Fm i) = fun _ => (0 : A) := funext fun i => by rw [hF i, sub_self]
  rw [z, hU, sub_self]
  refine ⟨by simp [E], ?_⟩
  fin_cases i <;> simp [B, curl]

end TopDown.Charge.MaxwellEquations
