import Mathlib
import TopDown.Bridge.LayerParity

/-!
# Boolean map alone makes every function, and what the layers allow (named gap "the floor is a universal computer") (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-344, BOT-345
**Shows:**
- `not_eval`, `or_eval`, `and_eval`: NOT, OR, AND are built from boolean map alone (textbook; by `decide` on the four rows). A boolean map circuit here is a tree with fan-out (`NC`): a wire may be read by many nodes, drawn as copies.
- `universal` (textbook: boolean map is functionally complete): for every `f : (Fin k → Bool) → Bool` there is a boolean map circuit computing it. `universal_fin`: every function of `n+1` bits. A circuit with no constant needs at least one input to make 0 and 1 from; `n = 0` is left out for that reason.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Put in by TopDown/Floor/step Universal (held_universal); the alternative cure is a node that passes a wire bare (BOT-184's node of three). open_class: assumption. Hostile batch read 28 Nov (.json).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NorUniversal

inductive NC (ι : Type) : Type
  | inp : ι → NC ι
  | nor : NC ι → NC ι → NC ι

def NC.eval {ι : Type} : NC ι → (ι → Bool) → Bool
  | .inp i, x => x i
  | .nor a b, x => !(a.eval x || b.eval x)

def NC.depth {ι : Type} : NC ι → ℕ
  | .inp _ => 0
  | .nor a b => max a.depth b.depth + 1

def NC.not {ι : Type} (a : NC ι) : NC ι := .nor a a
def NC.or {ι : Type} (a b : NC ι) : NC ι := (NC.nor a b).not
def NC.and {ι : Type} (a b : NC ι) : NC ι := NC.nor a.not b.not

theorem not_eval {ι : Type} (a : NC ι) (x : ι → Bool) : a.not.eval x = !(a.eval x) := by
  simp [NC.not, NC.eval]

theorem or_eval {ι : Type} (a b : NC ι) (x : ι → Bool) :
    (a.or b).eval x = (a.eval x || b.eval x) := by
  simp [NC.or, NC.not, NC.eval]

theorem and_eval {ι : Type} (a b : NC ι) (x : ι → Bool) :
    (a.and b).eval x = (a.eval x && b.eval x) := by
  simp [NC.and, NC.not, NC.eval]

/-- The three on the four rows of two bits, by `decide`. -/
theorem gates_rows : (∀ a : Bool, (!(a || a)) = !a) ∧ (∀ a b : Bool, (!(!(a || b) || !(a || b))) = (a || b)) ∧
    (∀ a b : Bool, (!(!(a || a) || !(b || b))) = (a && b)) := by
  decide

theorem universal {ι : Type} (i0 : ι) : ∀ (k : ℕ) (v : Fin k → ι) (f : (Fin k → Bool) → Bool),
    ∃ c : NC ι, ∀ x : ι → Bool, c.eval x = f (fun j => x (v j)) := by
  intro k
  induction k with
  | zero =>
    intro v f
    have top : ∃ c : NC ι, ∀ x, c.eval x = true := by
      refine ⟨(NC.inp i0).or (NC.inp i0).not, fun x => ?_⟩
      rw [or_eval, not_eval]; simp [NC.eval]
    obtain ⟨t, ht⟩ := top
    by_cases h : f (fun j => j.elim0) = true
    · refine ⟨t, fun x => ?_⟩
      have : (fun j => x (v j)) = (fun j : Fin 0 => j.elim0) := funext fun j => j.elim0
      rw [this, ht, h]
    · refine ⟨t.not, fun x => ?_⟩
      have : (fun j => x (v j)) = (fun j : Fin 0 => j.elim0) := funext fun j => j.elim0
      rw [this, not_eval, ht]
      simpa using (Bool.not_eq_true _ |>.mp h).symm
  | succ k ih =>
    intro v f
    obtain ⟨c1, h1⟩ := ih (fun j => v j.succ) (fun z => f (Fin.cons true z))
    obtain ⟨c0, h0⟩ := ih (fun j => v j.succ) (fun z => f (Fin.cons false z))
    refine ⟨((NC.inp (v 0)).and c1).or ((NC.inp (v 0)).not.and c0), fun x => ?_⟩
    rw [or_eval, and_eval, and_eval, not_eval, h1, h0]
    have key : (fun j => x (v j)) = Fin.cons (x (v 0)) (fun j : Fin k => x (v j.succ)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [key]
    cases hx : x (v 0) <;> simp [NC.eval, hx]

/-- Every function of `n + 1` bits is a NOR circuit. -/
theorem universal_fin (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) :
    ∃ c : NC (Fin (n + 1)), ∀ x, c.eval x = f x := by
  obtain ⟨c, hc⟩ := universal (0 : Fin (n + 1)) (n + 1) id f
  exact ⟨c, hc⟩

/-! ## The layered caveat (reusing `Physics.LayerParity.Lay`) -/

open TopDown.Bridge.LayerParity in
/-- In a strictly layered NOR net with all inputs entering at layer 0, no wire of any layer is XOR. -/
theorem layered_never_xor (L : ℕ) (c : Lay (Fin 2) L) :
    ¬ ∀ x : Fin 2 → Bool, c.eval x = xor (x 0) (x 1) := by
  intro h
  have h00 : c.eval ![false, false] = false := by rw [h]; decide
  have h01 : c.eval ![false, true] = true := by rw [h]; decide
  have h11 : c.eval ![true, true] = false := by rw [h]; decide
  have le1 : ∀ i, (![false, false] : Fin 2 → Bool) i ≤ (![false, true] : Fin 2 → Bool) i := by
    intro i; fin_cases i <;> decide
  have le2 : ∀ i, (![false, true] : Fin 2 → Bool) i ≤ (![true, true] : Fin 2 → Bool) i := by
    intro i; fin_cases i <;> decide
  rcases Nat.even_or_odd L with he | ho
  · have := ((Lay.mono c _ _ le2).1 he); rw [h01, h11] at this; exact absurd this (by decide)
  · have := ((Lay.mono c _ _ le1).2 ho); rw [h01, h00] at this; exact absurd this (by decide)

/-! ## Held inputs: the input is present at every layer -/

/-- Layered NOR net where an input may be read at any layer (BOT-327's setting: it enters at any tick). -/
inductive LayH (ι : Type) : ℕ → Type
  | inp : {L : ℕ} → ι → LayH ι L
  | nor : {L : ℕ} → LayH ι L → LayH ι L → LayH ι (L + 1)

def LayH.eval {ι : Type} : {L : ℕ} → LayH ι L → (ι → Bool) → Bool
  | _, .inp i, x => x i
  | _, .nor a b, x => !(a.eval x || b.eval x)

theorem held_universal {ι : Type} (c : NC ι) : ∀ L, c.depth ≤ L →
    ∃ w : LayH ι L, ∀ x, w.eval x = c.eval x := by
  induction c with
  | inp i => intro L _; exact ⟨.inp i, fun x => rfl⟩
  | nor a b iha ihb =>
    intro L hL
    simp only [NC.depth] at hL
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    obtain ⟨wa, ha⟩ := iha L' (by omega)
    obtain ⟨wb, hb⟩ := ihb L' (by omega)
    exact ⟨.nor wa wb, fun x => by simp [LayH.eval, NC.eval, ha, hb]⟩

theorem held_universal_every {ι : Type} (i0 : ι) (k : ℕ) (v : Fin k → ι)
    (f : (Fin k → Bool) → Bool) :
    ∃ d : ℕ, ∀ L, d ≤ L → ∃ w : LayH ι L, ∀ x, w.eval x = f (fun j => x (v j)) := by
  obtain ⟨c, hc⟩ := universal i0 k v f
  refine ⟨c.depth, fun L hL => ?_⟩
  obtain ⟨w, hw⟩ := held_universal c L hL
  exact ⟨w, fun x => by rw [hw, hc]⟩

end TopDown.Floor.NorUniversal
