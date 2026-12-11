import Mathlib

/-!
# Where does a difference come from in a node graph that goes one node a tick? (A link spanning two layers?) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-318
**Shows:**
- Formalises top-down statements including Lay.mono.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Partly answered (exploration of 28 Nov.md, with its hostile second read.json). The candidate 'a link is two consecutive whole layers' is answered NO: with every old wire read twice the link counts the nodes whose inputs differ and nothing.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.LayerParity

inductive Lay (ι : Type) : ℕ → Type
  | inp : ι → Lay ι 0
  | const : Bool → Lay ι 0
  | nor : {L : ℕ} → Lay ι L → Lay ι L → Lay ι (L + 1)

def Lay.eval {ι : Type} : {L : ℕ} → Lay ι L → (ι → Bool) → Bool
  | _, .inp i, x => x i
  | _, .const b, _ => b
  | _, .nor c d, x => !(c.eval x || d.eval x)

theorem Lay.mono {ι : Type} : ∀ {L : ℕ} (c : Lay ι L) (x y : ι → Bool), (∀ i, x i ≤ y i) →
    (Even L → c.eval x ≤ c.eval y) ∧ (Odd L → c.eval y ≤ c.eval x) := by
  intro L c
  induction c with
  | inp i => intro x y h; exact ⟨fun _ => h i, fun ho => absurd ho (by decide)⟩
  | const b => intro x y _; exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
  | @nor L c d ihc ihd =>
    intro x y h
    have hc := ihc x y h
    have hd := ihd x y h
    constructor
    · intro he
      have ho : Odd L := by rcases Nat.even_add_one.mp he with h'; exact Nat.not_even_iff_odd.mp h'
      have a1 := hc.2 ho; have a2 := hd.2 ho
      simp only [Lay.eval]
      revert a1 a2
      cases c.eval x <;> cases c.eval y <;> cases d.eval x <;> cases d.eval y <;> decide
    · intro ho
      have he : Even L := by
        rcases ho with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have a1 := hc.1 he; have a2 := hd.1 he
      simp only [Lay.eval]
      revert a1 a2
      cases c.eval x <;> cases c.eval y <;> cases d.eval x <;> cases d.eval y <;> decide

end TopDown.Bridge.LayerParity
