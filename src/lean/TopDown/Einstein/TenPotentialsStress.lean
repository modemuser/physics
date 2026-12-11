import TopDown.Einstein.EnergyMomentumKept

/-!
# The ten potentials' own stress: bodies of any speed in the balance, and the next source (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-043
**Shows:**
- Formalises top-down statements including tenStress_div, ten_balance, ten_kept, tenStress_at_rest, stress4_split.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.TenPotentialsStress

open TopDown.Einstein.LinearisedEinstein TopDown.Einstein.EnergyMomentumKept

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- The sum over two indices, each with the time term taken with a minus. -/
def SS (f : Fin 4 → Fin 4 → A) : A := S4 (fun a => S4 (fun b => f a b))

/-- The ten potentials' own stress. -/
def tenStress (Ψ : Fin 4 → Fin 4 → A) (m n : Fin 4) : A :=
  (SS (fun a b => stress4 D (Ψ a b) (Ψ a b) m n) + SS (fun a b => stress4 D (Ψ a b) (Ψ a b) m n))
    - stress4 D (tr Ψ) (tr Ψ) m n

/-- **The divergence of the ten's stress.** -/
theorem tenStress_div (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Ψ : Fin 4 → Fin 4 → A)
    (n : Fin 4) :
    S4 (fun l => D l (tenStress D Ψ l n)) =
      4 * SS (fun a b => D n (Ψ a b) * box D (Ψ a b)) - 2 * (D n (tr Ψ) * box D (tr Ψ)) := by
  have h : ∀ a b, S4 (fun l => D l (stress4 D (Ψ a b) (Ψ a b) l n)) =
      2 * (D n (Ψ a b) * box D (Ψ a b)) := fun a b => by rw [stress4_div D hD]; ring
  have ht : S4 (fun l => D l (stress4 D (tr Ψ) (tr Ψ) l n)) =
      2 * (D n (tr Ψ) * box D (tr Ψ)) := by rw [stress4_div D hD]; ring
  have e : S4 (fun l => D l (tenStress D Ψ l n)) =
      2 * SS (fun a b => S4 (fun l => D l (stress4 D (Ψ a b) (Ψ a b) l n)))
        - S4 (fun l => D l (stress4 D (tr Ψ) (tr Ψ) l n)) := by
    unfold tenStress SS S4
    simp only [map_add, map_sub, map_neg]
    ring
  rw [e, ht]
  simp only [h]
  unfold SS S4
  ring

/-- **Bodies of any speed and the ten potentials keep energy and momentum.** -/
theorem ten_balance (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Ψ T : Fin 4 → Fin 4 → A) (κ : A)
    (hbox : ∀ m n, box D (Ψ m n) = -(κ * T m n)) (n : Fin 4) :
    S4 (fun l => D l (tenStress D Ψ l n)) = -(κ * SS (fun a b => T a b * D n (hOf Ψ a b))) := by
  have e2 : box D (tr Ψ) = -(κ * tr T) := by
    unfold tr S4
    simp only [box_add, box_neg, hbox]
    ring
  rw [tenStress_div D hD, e2]
  simp only [hbox]
  unfold SS S4 hOf
  simp only [map_add, map_sub, D_eta_mul]
  unfold tr S4
  simp [eta]
  ring

/-- **Kept when the bodies' part changes by the textbook's rate.** -/
theorem ten_kept (hD : ∀ a b x, D a (D b x) = D b (D a x)) (Ψ T : Fin 4 → Fin 4 → A) (κ P : A)
    (hbox : ∀ m n, box D (Ψ m n) = -(κ * T m n)) (n : Fin 4)
    (hP : 2 * P = SS (fun a b => T a b * D n (hOf Ψ a b))) :
    2 * κ * P + S4 (fun l => D l (tenStress D Ψ l n)) = 0 := by
  rw [ten_balance D hD Ψ T κ hbox n, ← hP]; ring

/-- **At rest it is gravity's field stress.** With the clock's potential alone the ten's stress
is `stress4 U U`. -/
theorem tenStress_at_rest (U : A) (m n : Fin 4) :
    tenStress D (fun a b => if a = 0 ∧ b = 0 then U else 0) m n = stress4 D U U m n := by
  unfold tenStress SS tr S4
  simp [stress4, pair4, S4]

/-- **Gravity's stress less the electric one, in space and time.** -/
theorem stress4_split (u v : A) (m n : Fin 4) :
    stress4 D (u + v) (u + v) m n - stress4 D (u - v) (u - v) m n = 4 * stress4 D u v m n := by
  unfold stress4 pair4 S4
  simp only [map_add, map_sub]
  ring

end TopDown.Einstein.TenPotentialsStress
