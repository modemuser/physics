import Mathlib
import TopDown.Einstein.LinearisedEinstein

/-!
# A relabelling of positions and times changes no curvature (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-061
**Shows:**
- Formalises top-down statements including ricci2_relabel, ricci2_add, ricci2_relabel_invariant, field_wave_is_relabelling, field_wave_flat.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.Relabelling

open TopDown.Einstein.LinearisedEinstein

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- The change of `h` under a relabelling `ξ`. -/
def relabel (ξ : Fin 4 → A) (m n : Fin 4) : A := D m (ξ n) + D n (ξ m)

/-- **A relabelling has no linearised Ricci tensor.** -/
theorem ricci2_relabel (hD : ∀ a b x, D a (D b x) = D b (D a x)) (ξ : Fin 4 → A) (m n : Fin 4) :
    ricci2 D (relabel D ξ) m n = 0 := by
  unfold ricci2 box tr S4 relabel
  simp only [map_add, map_neg]
  fin_cases m <;> fin_cases n <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hD 1 0, hD 2 0, hD 3 0, hD 2 1, hD 3 1,
      hD 3 2] <;> ring

/-- The linearised Ricci tensor adds. -/
theorem ricci2_add (h k : Fin 4 → Fin 4 → A) (m n : Fin 4) :
    ricci2 D (fun a b => h a b + k a b) m n = ricci2 D h m n + ricci2 D k m n := by
  unfold ricci2 box tr S4
  simp only [map_add, map_neg]
  ring

/-- **Adding a relabelling changes no curvature at first order.** -/
theorem ricci2_relabel_invariant (hD : ∀ a b x, D a (D b x) = D b (D a x))
    (h : Fin 4 → Fin 4 → A) (ξ : Fin 4 → A) (m n : Fin 4) :
    ricci2 D (fun a b => h a b + relabel D ξ a b) m n = ricci2 D h m n := by
  rw [ricci2_add, ricci2_relabel D hD, add_zero]

/-- The wave's direction, with the index down: `k = (−1, 0, 0, 1)`. -/
def kv : Fin 4 → A := ![-1, 0, 0, 1]

/-- A wave of the field with its flow and tensor entry is a relabelling by `ξ = k G`, where `G`
changes only along `t − z` at the rate `g`. -/
theorem field_wave_is_relabelling (G g : A) (h0 : D 0 G = -g) (h1 : D 1 G = 0) (h2 : D 2 G = 0)
    (h3 : D 3 G = g) (m n : Fin 4) :
    relabel D (fun a => kv a * G) m n = kv m * kv n * (g + g) := by
  unfold relabel kv
  fin_cases m <;> fin_cases n <;> simp [h0, h1, h2, h3]

/-- Its linearised Ricci tensor is zero: nothing waves. -/
theorem field_wave_flat (hD : ∀ a b x, D a (D b x) = D b (D a x)) (G g : A) (h0 : D 0 G = -g)
    (h1 : D 1 G = 0) (h2 : D 2 G = 0) (h3 : D 3 G = g) (m n : Fin 4) :
    ricci2 D (fun a b => (kv a * kv b * (g + g) : A)) m n = 0 := by
  have h : (fun a b => (kv a * kv b * (g + g) : A)) = relabel D (fun a => kv a * G) := by
    funext a b
    exact (field_wave_is_relabelling D G g h0 h1 h2 h3 a b).symm
  rw [h]
  exact ricci2_relabel D hD _ m n

end TopDown.Einstein.Relabelling
