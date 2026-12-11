import TopDown.Einstein.LinearisedEinstein

/-!
# The field's stress in space and time: energy and momentum kept between bodies and field (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-041, EIN-058
**Shows:**
- Formalises top-down statements including stress4_symm, stress4_div, stress4_kept, balance4, kept4_iff, gauge_kept.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.EnergyMomentumKept

open TopDown.Einstein.LinearisedEinstein

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- `∂u·∂v` with the flat metric. -/
def pair4 (u v : A) : A := S4 (fun l => D l u * D l v)

/-- The stress of two tables in space and time. -/
def stress4 (u v : A) (m n : Fin 4) : A :=
  D m u * D n v + D n u * D m v - eta m n * pair4 D u v

theorem stress4_symm (u v : A) (m n : Fin 4) : stress4 D u v m n = stress4 D u v n m := by
  unfold stress4 eta
  by_cases h : m = n
  · subst h; ring
  · have h' : ¬ n = m := fun e => h e.symm
    simp only [h, h', ite_false]; ring

/-- **The divergence of the field's stress**: `∂^μT_μν = ∂_νu·□v + □u·∂_νv`. -/
theorem stress4_div (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A) (n : Fin 4) :
    S4 (fun l => D l (stress4 D u v l n)) = D n u * box D v + box D u * D n v := by
  fin_cases n <;>
    simp [stress4, pair4, S4, box, eta, Derivation.leibniz] <;>
    simp only [hD 1 0, hD 2 0, hD 3 0, hD 2 1, hD 3 1, hD 3 2] <;>
    ring

/-- **Where there is no matter the stress is kept.** -/
theorem stress4_kept (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A) (hu : box D u = 0)
    (hv : box D v = 0) (n : Fin 4) : S4 (fun l => D l (stress4 D u v l n)) = 0 := by
  rw [stress4_div D hD, hu, hv]; ring

/-- What matter at a place gains, times `4π`: `−□U·∂_νU + □F·∂_νF`, `U = u + v`, `F = u − v`. -/
def pull4 (u v : A) (n : Fin 4) : A :=
  -box D (u + v) * D n (u + v) - -box D (u - v) * D n (u - v)

/-- **Energy and momentum are kept between bodies and field**: `2·∂^μT_μν + pull4_ν = 0`. -/
theorem balance4 (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A) (n : Fin 4) :
    2 * S4 (fun l => D l (stress4 D u v l n)) + pull4 D u v n = 0 := by
  rw [stress4_div D hD]
  unfold pull4
  rw [box_add, box_sub]
  simp only [map_add, map_sub]
  ring

/-- **Kept exactly when the bodies' part changes by `pull4`.** -/
theorem kept4_iff (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v P : A) (n : Fin 4) :
    2 * S4 (fun l => D l (stress4 D u v l n)) + P = 0 ↔ P = pull4 D u v n := by
  have h := balance4 D hD u v n
  constructor
  · intro hP; linear_combination hP - h
  · intro hP; rw [hP]; exact h

/-- **The rule in time keeps its own condition.** Potentials of the bodies' part `B` and the
field's stress together, with the bodies' part changing by what the field's stress loses: the
d'Alembertian of the potentials' divergence is nothing. -/
theorem gauge_kept (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v : A)
    (Ψ B : Fin 4 → Fin 4 → A) (κ : A) (hκ : ∀ a, D a κ = 0)
    (hbox : ∀ m n, box D (Ψ m n) = -(κ * (B m n + stress4 D u v m n)))
    (hB : ∀ n, S4 (fun l => D l (B l n)) = -(D n u * box D v + box D u * D n v)) (n : Fin 4) :
    box D (S4 (fun l => D l (Ψ l n))) = 0 := by
  rw [gauge_from_conservation D hD Ψ (fun m n => B m n + stress4 D u v m n) κ hκ hbox n]
  have e : S4 (fun l => D l (B l n + stress4 D u v l n)) =
      S4 (fun l => D l (B l n)) + S4 (fun l => D l (stress4 D u v l n)) := by
    unfold S4; simp only [map_add]; ring
  rw [e, hB n, stress4_div D hD]
  ring

end TopDown.Einstein.EnergyMomentumKept
