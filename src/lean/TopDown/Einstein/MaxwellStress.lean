import TopDown.Einstein.TenPotentialsStress

/-!
# The electric and magnetic field's stress, and the force on charge of any speed (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-044
**Shows:**
- Formalises top-down statements including maxStress_symm, maxwell_balance, maxStress_at_rest.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.MaxwellStress

open TopDown.Einstein.LinearisedEinstein TopDown.Einstein.EnergyMomentumKept TopDown.Einstein.TenPotentialsStress

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- The field of four potentials. -/
def fld (P : Fin 4 → A) (m n : Fin 4) : A := D m (P n) - D n (P m)

/-- The charge and current of the field: `J_ν = ∂^μF_μν`. -/
def cur (P : Fin 4 → A) (n : Fin 4) : A := S4 (fun l => D l (fld D P l n))

/-- Four times Maxwell's stress. -/
def maxStress (P : Fin 4 → A) (m n : Fin 4) : A :=
  4 * S4 (fun l => fld D P m l * fld D P n l) -
    eta m n * SS (fun a b => fld D P a b * fld D P a b)

theorem maxStress_symm (P : Fin 4 → A) (m n : Fin 4) :
    maxStress D P m n = maxStress D P n m := by
  unfold maxStress eta S4
  by_cases h : m = n
  · subst h; ring
  · have h' : ¬ n = m := fun e => h e.symm
    simp only [h, h', ite_false]; ring

set_option maxHeartbeats 4000000 in
/-- **The field's stress loses what charge and current gain**, at any speed. -/
theorem maxwell_balance (hD : ∀ a b x, D a (D b x) = D b (D a x)) (P : Fin 4 → A) (n : Fin 4) :
    S4 (fun m => D m (maxStress D P m n)) = 4 * S4 (fun l => cur D P l * fld D P n l) := by
  have d4 : ∀ k, D k (4 : A) = 0 := fun k => by
    have : (4 : A) = ((4 : ℤ) : A) := by norm_num
    rw [this]; exact (D k).map_intCast 4
  fin_cases n <;>
    simp [maxStress, cur, fld, SS, S4, eta, Derivation.leibniz, d4] <;>
    simp only [hD 1 0, hD 2 0, hD 3 0, hD 2 1, hD 3 1, hD 3 2] <;>
    ring

/-- **At rest it is the electric half.** For a potential at rest in time (`A₀ = F`, the others
nothing), four times Maxwell's stress in space is `−2·stress4 F F`. -/
theorem maxStress_at_rest (F : A) (hF : D 0 F = 0) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    maxStress D (fun k => if k = 0 then F else 0) i j = -(2 * stress4 D F F i j) := by
  fin_cases i <;> fin_cases j <;>
    first
      | (simp at hi; done)
      | (simp at hj; done)
      | (simp [maxStress, fld, SS, S4, eta, stress4, pair4, hF]; try ring)

end TopDown.Einstein.MaxwellStress
