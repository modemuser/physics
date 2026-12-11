import Mathlib
import TopDown.Floor.GateOfThree

/-!
# A ring with one wall: what a lossless loop keeps, and what a wall must write (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-269
**Shows:**
- R1 `lossless_never_merges`, `node ring never merges`: for ANY one-to-one step `f` on ANY type, two different states stay different after any number of ticks; so a flipped bit is never undone by the ring alone.
- R2 `tape_bound`, `tape_bound_bits`: for ANY finite state set `S`, wall `w : S → S` and tape `t : S → T`, if `(w, t)` is one-to-one (the tape lets the wall be run backward) and `k` states go to one state, then `T` has at least `k` entries; with `T` holding `b` bits, `k ≤ 2^b`, so a wall that maps `k` states to one.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.RingWithWall

/-! ## R1. A one-to-one step never merges two states -/

theorem lossless_never_merges {S : Type*} (f : S → S) (hf : Function.Injective f) (n : ℕ)
    {x y : S} (h : x ≠ y) : f^[n] x ≠ f^[n] y :=
  fun e => h ((hf.iterate n) e)

open TopDown.Floor.GateOfThree in
theorem gate_ring_never_merges {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G)
    (n : ℕ) {x y : G → Fin 3 → Bool} (h : x ≠ y) : (step π s)^[n] x ≠ (step π s)^[n] y :=
  lossless_never_merges _ (stepEquiv π s).injective n h

/-! ## R2. A wall that merges k states writes at least log2 k bits -/

theorem tape_bound {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] (w : S → S) (t : S → T)
    (hinj : Function.Injective fun s => (w s, t s)) (y : S) :
    (Finset.univ.filter fun s => w s = y).card ≤ Fintype.card T := by
  classical
  refine Finset.card_le_card_of_injOn t (fun _ _ => Finset.mem_univ _) ?_
  intro a ha b hb e
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
  exact hinj (by simp [ha, hb, e])

theorem tape_bound_bits {S : Type*} [Fintype S] [DecidableEq S] (b : ℕ) (w : S → S)
    (t : S → Fin b → Bool) (hinj : Function.Injective fun s => (w s, t s)) (y : S) :
    (Finset.univ.filter fun s => w s = y).card ≤ 2 ^ b := by
  have := tape_bound w t hinj y
  simpa using this

/-! ## R3. Majority of three copies with the syndrome as tape -/

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem maj_corrects_one_flip : ∀ c : Bool,
    maj (!c) c c = c ∧ maj c (!c) c = c ∧ maj c c (!c) = c := by decide

theorem maj_fiber : ∀ c : Bool,
    (Finset.univ.filter fun s : Bool × Bool × Bool => maj s.1 s.2.1 s.2.2 = c).card = 4 := by decide

theorem maj_syndrome_injective :
    Function.Injective fun s : Bool × Bool × Bool =>
      (maj s.1 s.2.1 s.2.2, xor s.1 s.2.1, xor s.2.1 s.2.2) := by decide

/-! ## R4. A wall that cleans one flip needs redundancy in the patterns -/

/-- flip bit `i` of a pattern. -/
def flipAt {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)

theorem correcting_wall_needs_redundancy (n : ℕ) (C : Finset (Fin n → Bool))
    (w : (Fin n → Bool) → (Fin n → Bool))
    (h0 : ∀ c ∈ C, w c = c) (h1 : ∀ c ∈ C, ∀ i, w (flipAt i c) = c) :
    C.card * (n + 1) ≤ 2 ^ n := by
  classical
  let g : (Fin n → Bool) × Option (Fin n) → (Fin n → Bool) := fun p =>
    match p.2 with
    | none => p.1
    | some i => flipAt i p.1
  have hw : ∀ p ∈ (C ×ˢ (Finset.univ : Finset (Option (Fin n)))), w (g p) = p.1 := by
    rintro ⟨c, o⟩ hp
    have hc : c ∈ C := (Finset.mem_product.1 hp).1
    cases o with
    | none => exact h0 c hc
    | some i => exact h1 c hc i
  have hne : ∀ (c : Fin n → Bool) (i : Fin n), flipAt i c ≠ c := by
    intro c i e
    have := congrFun e i
    simp [flipAt] at this
  have hinj : Set.InjOn g ↑(C ×ˢ (Finset.univ : Finset (Option (Fin n)))) := by
    rintro ⟨c, o⟩ hp ⟨c', o'⟩ hp' e
    have p1 := hw _ hp
    have p2 := hw _ hp'
    simp only at p1 p2
    have hcc : c = c' := by rw [← p1, ← p2]; exact congrArg w e
    subst hcc
    cases o <;> cases o' <;> simp only [g] at e
    · rfl
    · exact absurd e.symm (hne _ _)
    · exact absurd e (hne _ _)
    · have hi := congrFun e
      rename_i i j
      by_contra hij
      have hij' : i ≠ j := fun h => hij (by rw [h])
      have := hi i
      simp [flipAt, Function.update_apply, hij'] at this
  have := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  simpa [Finset.card_product, Fintype.card_fun, mul_comm] using this

end TopDown.Floor.RingWithWall
