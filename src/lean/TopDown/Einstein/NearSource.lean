import Mathlib
import TopDown.Einstein.LinearisedEinstein
import TopDown.Einstein.Relabelling

/-!
# Two labellings for a source near at hand (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-061
**Shows:**
- Formalises top-down statements including ricci2_00_share, ricci2_0i_share, clock_plain_iff, time_relabel_share, same_source_relabelled.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.NearSource

open TopDown.Einstein.LinearisedEinstein TopDown.Einstein.Relabelling

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- Clock part `a`, ruler part `b` alike in all directions, flow part `f` (only `f 1, f 2, f 3` used). -/
def hShare (a b : A) (f : Fin 4 → A) (m n : Fin 4) : A :=
  if m = 0 then (if n = 0 then a else f n) else (if n = 0 then f m else (if m = n then b else 0))

/-- The divergence of the flow part. -/
def divf (f : Fin 4 → A) : A := D 1 (f 1) + D 2 (f 2) + D 3 (f 3)

/-- The sum of second differences in space. -/
def lap3 (x : A) : A := D 1 (D 1 x) + D 2 (D 2 x) + D 3 (D 3 x)

/-- **The clock's equation.** -/
theorem ricci2_00_share (hD : ∀ a b x, D a (D b x) = D b (D a x)) (a b : A) (f : Fin 4 → A) :
    ricci2 D (hShare a b f) 0 0 = 2 * D 0 (divf D f) - lap3 D a - 3 * D 0 (D 0 b) := by
  unfold ricci2 box tr S4 hShare divf lap3
  simp [hD 1 0, hD 2 0, hD 3 0]
  ring

/-- **A mixed equation.** -/
theorem ricci2_0i_share (hD : ∀ a b x, D a (D b x) = D b (D a x)) (a b : A) (f : Fin 4 → A)
    (i : Fin 4) (hi : i ≠ 0) :
    ricci2 D (hShare a b f) 0 i = -(2 * D 0 (D i b)) + D i (divf D f) - lap3 D (f i) := by
  unfold ricci2 box tr S4 hShare divf lap3
  fin_cases i
  · exact absurd rfl hi
  all_goals
    simp [hD 1 0, hD 2 0, hD 3 0, hD 2 1, hD 3 1, hD 3 2]
    ring

/-- **When the clock obeys the plain rule.** Outside matter (`R₀₀ = 0`), the clock part's second
differences in space add to nothing exactly when `2 ∂ₜ(div f) = 3 ∂ₜ² b`. -/
theorem clock_plain_iff (hD : ∀ a b x, D a (D b x) = D b (D a x)) (a b : A) (f : Fin 4 → A)
    (hvac : ricci2 D (hShare a b f) 0 0 = 0) :
    lap3 D a = 0 ↔ 2 * D 0 (divf D f) = 3 * D 0 (D 0 b) := by
  rw [ricci2_00_share D hD] at hvac
  constructor
  · intro h
    linear_combination hvac + h
  · intro h
    linear_combination h - hvac

/-- **A relabelling of time moves the clock and the flow together.** -/
theorem time_relabel_share (a b x : A) (f : Fin 4 → A) (m n : Fin 4) :
    hShare a b f m n + relabel D (fun k => if k = 0 then x else 0) m n
      = hShare (a + (D 0 x + D 0 x)) b (fun k => f k + D k x) m n := by
  unfold hShare relabel
  fin_cases m <;> fin_cases n <;> simp

/-- **Any relabelling of the dynamic paper's labelling has the same source.** -/
theorem same_source_relabelled (hD : ∀ a b x, D a (D b x) = D b (D a x))
    (Ψ T : Fin 4 → Fin 4 → A) (κ : A) (hbox : ∀ m n, box D (Ψ m n) = -(κ * T m n))
    (hgΨ : ∀ n, S4 (fun l => D l (Ψ l n)) = 0) (ξ : Fin 4 → A) (m n : Fin 4) :
    ricci2 D (fun a b => hOf Ψ a b + relabel D ξ a b) m n
        + ricci2 D (fun a b => hOf Ψ a b + relabel D ξ a b) m n
      = 2 * (4 * (κ * T m n) - 2 * (κ * (eta m n * tr T))) := by
  rw [ricci2_relabel_invariant D hD]
  exact einstein_first_order D hD Ψ T κ hbox hgΨ m n

end TopDown.Einstein.NearSource
