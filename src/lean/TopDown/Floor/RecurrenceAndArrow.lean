import Mathlib
import TopDown.Floor.GateOfThree

/-!
# Recurrence, and what an arrow of time needs (BOT-189, COS-053, WAL-010) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** COS-057
**Shows:**
- R1 `recurs_of_injective`: on ANY finite set of states, any one-to-one step brings every state back (some `k > 0` with `step^[k] x = x`). `node ring recurs`: the node ring's step is such a step, so this is `ring_returns` again, with the reason (one-to-one plus finite) stated alone.
- R2 `layered`: a machine whose states live in layers `V 0, V 1, ...`, the step taking layer `t` into layer `t+1` by a one-to-one map `g t`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.RecurrenceAndArrow

/-! ## R1. A finite, one-to-one step comes back -/

/-- **Recurrence.** On a finite set, a one-to-one step returns every state. -/
theorem recurs_of_injective {S : Type} [Finite S] (f : S → S) (hf : Function.Injective f)
    (x : S) : ∃ k, 0 < k ∧ f^[k] x = x := by
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  let e : Equiv.Perm S := Equiv.ofBijective f hb
  refine ⟨orderOf e, orderOf_pos _, ?_⟩
  have h : (⇑e)^[orderOf e] = ⇑(e ^ orderOf e) := (Equiv.Perm.coe_pow _ _).symm
  have he : (⇑e) = f := rfl
  rw [← he, h, pow_orderOf_eq_one]; rfl

/-- The gate ring is one such step (G3 of `Floor/GateOfThree`): one-to-one on a finite set. -/
theorem gate_ring_recurs (N : ℕ) [NeZero N] (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ZMod N)
    (x : ZMod N → Fin 3 → Bool) :
    ∃ k, 0 < k ∧ (TopDown.Floor.GateOfThree.step π s)^[k] x = x :=
  recurs_of_injective (TopDown.Floor.GateOfThree.step π s) (TopDown.Floor.GateOfThree.stepEquiv π s).injective x

/-! ## A clock: a count that rises by one a tick forbids return -/

/-- If a count `ℓ` of the states rises by exactly one a tick, no state returns. -/
theorem no_return_of_clock {X : Type} (F : X → X) (ℓ : X → ℕ) (h : ∀ x, ℓ (F x) = ℓ x + 1)
    (x : X) {k : ℕ} (hk : 0 < k) : F^[k] x ≠ x := by
  have key : ∀ k : ℕ, ℓ (F^[k] x) = ℓ x + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', h, ih]; ring
  intro heq
  have := key k
  rw [heq] at this
  omega

/-! ## R2. A growing state set: one-to-one, nothing lost, no return -/

/-- The states of all layers together: a layer number and a state in that layer. -/
abbrev Layered (V : ℕ → Type) := Σ t, V t

/-- The step: layer `t` into layer `t + 1` by `g t`. -/
def layeredStep {V : ℕ → Type} (g : ∀ t, V t → V (t + 1)) : Layered V → Layered V :=
  fun x => ⟨x.1 + 1, g x.1 x.2⟩

/-- **Nothing is lost.** If each `g t` is one-to-one, so is the whole step. -/
theorem layered_injective {V : ℕ → Type} (g : ∀ t, V t → V (t + 1))
    (hg : ∀ t, Function.Injective (g t)) : Function.Injective (layeredStep g) := by
  rintro ⟨t, a⟩ ⟨u, b⟩ h
  simp only [layeredStep, Sigma.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have ht : t = u := by omega
  subst ht
  have : g t a = g t b := eq_of_heq h2
  rw [hg t this]

/-- **No state returns**, whatever the layers are. -/
theorem layered_no_return {V : ℕ → Type} (g : ∀ t, V t → V (t + 1)) (x : Layered V)
    {k : ℕ} (hk : 0 < k) : (layeredStep g)^[k] x ≠ x :=
  no_return_of_clock (layeredStep g) (fun y => y.1) (fun _ => rfl) x hk

/-- **The step is not onto**: no state of layer 0 is reached, so it is not a permutation and
recurrence (R1) does not apply. -/
theorem layered_not_onto {V : ℕ → Type} (g : ∀ t, V t → V (t + 1)) (a : V 0) :
    ∀ y, layeredStep g y ≠ (⟨0, a⟩ : Layered V) := by
  rintro ⟨t, b⟩ h
  simp only [layeredStep, Sigma.mk.injEq] at h
  omega

/-- No state of layer `t + 1` is a state of layer `t` (the layer number is part of the state). -/
theorem layers_disjoint {V : ℕ → Type} (t : ℕ) (a : V t) (b : V (t + 1)) :
    (⟨t, a⟩ : Layered V) ≠ ⟨t + 1, b⟩ := by
  intro h
  simp only [Sigma.mk.injEq] at h
  omega

/-- **Counts do not go down.** With finite layers and a one-to-one step, the room of layer
`t + 1` is at least that of layer `t`. -/
theorem layer_card_mono {V : ℕ → Type} [∀ t, Finite (V t)] (g : ∀ t, V t → V (t + 1))
    (hg : ∀ t, Function.Injective (g t)) (t : ℕ) : Nat.card (V t) ≤ Nat.card (V (t + 1)) :=
  Nat.card_le_card_of_injective _ (hg t)

open Classical in
/-- `n` starts in layer `t` (a finite set of them) are `n` different states in layer `t + k`. -/
theorem image_card {V : ℕ → Type} (g : ∀ t, V t → V (t + 1))
    (hg : ∀ t, Function.Injective (g t)) (A : Finset (Layered V)) :
    (A.image (layeredStep g)).card = A.card := by
  exact Finset.card_image_of_injective _ (layered_injective g hg)

/-! ### Example on the doubling of the graph (BOT-118), a guide only -/

/-- Layer `t`: bits on `2^t` wires. -/
abbrev Wires (t : ℕ) : Type := Fin (2 ^ t) → Bool

/-- Copy each wire to two: new wire `i` reads old wire `i / 2`. -/
def copyStep (t : ℕ) (x : Wires t) : Wires (t + 1) :=
  fun i => x ⟨i.1 / 2, by have h := i.2; have h2 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t; omega⟩

theorem copyStep_injective (t : ℕ) : Function.Injective (copyStep t) := by
  intro x y h
  funext j
  have := congrFun h ⟨2 * j.1, by have h := j.2; have h2 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t; omega⟩
  simpa [copyStep] using this

theorem copy_card_lt (t : ℕ) : Nat.card (Wires t) < Nat.card (Wires (t + 1)) := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  apply Nat.pow_lt_pow_right (by norm_num)
  rw [pow_succ]
  have : 0 < 2 ^ t := by positivity
  omega

/-- The doubling example never returns, though each step is one-to-one. -/
theorem copy_no_return (x : Layered Wires) {k : ℕ} (hk : 0 < k) :
    (layeredStep copyStep)^[k] x ≠ x := layered_no_return copyStep x hk

/-! ## R3. A finite net with a tape that only adds never returns its joint state -/

/-- The joint machine: run the net one step, append its entry to the tape. -/
def tapeStep {S E : Type} (step : S → S × E) : S × List E → S × List E :=
  fun p => ((step p.1).1, p.2 ++ [(step p.1).2])

/-- The tape's length is a clock. -/
theorem tape_length {S E : Type} (step : S → S × E) (p : S × List E) :
    (tapeStep step p).2.length = p.2.length + 1 := by
  simp [tapeStep]

/-- **The joint state never returns**, for any net (finite or not) and any step. -/
theorem tape_no_return {S E : Type} (step : S → S × E) (p : S × List E) {k : ℕ} (hk : 0 < k) :
    (tapeStep step)^[k] p ≠ p :=
  no_return_of_clock (tapeStep step) (fun q => q.2.length) (tape_length step) p hk

/-- **Still nothing is lost**: with the step one-to-one with its entry, the joint step is
one-to-one. -/
theorem tape_injective {S E : Type} (step : S → S × E) (hs : Function.Injective step) :
    Function.Injective (tapeStep step) := by
  rintro ⟨a, w⟩ ⟨b, v⟩ h
  simp only [tapeStep, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hl : w.length = v.length := by
    have := congrArg List.length h2; simpa using this
  have h3 := (List.append_inj h2 hl)
  have h4 : (step a).2 = (step b).2 := by simpa using h3.2
  have : step a = step b := Prod.ext h1 h4
  rw [hs this, h3.1]

end TopDown.Floor.RecurrenceAndArrow
