import Mathlib
import TopDown.Bridge.LoopSign

/-!
# A NOT on every link, the edge of a region, a seam, and a turning back (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-376, BOT-377
**Shows:**
- `ones_sum`: with a NOT on every link, the sign round a walk is its length (mod 2).
- `ones_is_relabelling`: if the places can be coloured so that every link joins two colours (a bipartite net), the NOT on every link is a relabelling of no NOTs at all (`ones_relabel_zero`), and every closed walk is even (`closed_even`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Computed on small nets; textbook in content (holonomy of a sign, a cut is a coboundary, half a flux through a ring). Put in: the place rule on amounts on arcs (P2 owed), the seam and edge as flipped links.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.SeamAndEdge

open TopDown.Bridge.LoopSign

variable {V E : Type} {src tgt : E → V}

/-- The length of a walk. -/
def wlen : ∀ {a b : V}, Walk src tgt a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .fwd _ w => wlen w + 1
  | _, _, .bwd _ w => wlen w + 1

/-- No NOT anywhere: the sign round any walk is 0. -/
theorem sum_zero : ∀ {a b : V} (w : Walk src tgt a b), w.sum (fun _ => (0 : ZMod 2)) = 0
  | _, _, .nil _ => by simp [Walk.sum]
  | _, _, .fwd e w => by simp only [Walk.sum, sum_zero w]; ring
  | _, _, .bwd e w => by simp only [Walk.sum, sum_zero w]; ring

/-- A sign that is 0 on every link gives 0 round every walk. -/
theorem sum_of_zero (s : E → ZMod 2) (h : ∀ e, s e = 0) : ∀ {a b : V} (w : Walk src tgt a b),
    w.sum s = 0
  | _, _, .nil _ => by simp [Walk.sum]
  | _, _, .fwd e w => by simp only [Walk.sum, h e, sum_of_zero s h w]; ring
  | _, _, .bwd e w => by simp only [Walk.sum, h e, sum_of_zero s h w]; ring

/-- A NOT on every link: the sign round a walk is its length. -/
theorem ones_sum : ∀ {a b : V} (w : Walk src tgt a b),
    w.sum (fun _ => (1 : ZMod 2)) = (wlen w : ZMod 2)
  | _, _, .nil _ => by simp [Walk.sum, wlen]
  | _, _, .fwd e w => by
      simp only [Walk.sum, wlen, ones_sum w]; push_cast; ring
  | _, _, .bwd e w => by
      simp only [Walk.sum, wlen, ones_sum w]; push_cast; ring

/-- Colour the places so every link joins two colours: a NOT on every link is a relabelling. -/
theorem ones_relabel_zero (c : V → ZMod 2) (h : ∀ e, c (src e) + c (tgt e) = 1) :
    relabel (src := src) (tgt := tgt) c (fun _ => 0) = fun _ => 1 := by
  funext e; simp only [relabel]; rw [zero_add]; exact h e

theorem ones_is_relabelling (c : V → ZMod 2) (h : ∀ e, c (src e) + c (tgt e) = 1) :
    ∃ r : V → ZMod 2, (fun _ => (1 : ZMod 2)) = relabel (src := src) (tgt := tgt) r (fun _ => 0) :=
  ⟨c, (ones_relabel_zero c h).symm⟩

/-- In a bipartite net every closed walk is even. -/
theorem closed_even (c : V → ZMod 2) (h : ∀ e, c (src e) + c (tgt e) = 1) {a : V}
    (w : Walk src tgt a a) : (wlen w : ZMod 2) = 0 := by
  have := relabel_closed (src := src) (tgt := tgt) c (fun _ => (0 : ZMod 2)) w
  rw [ones_relabel_zero c h, ones_sum] at this
  rw [this]; simp [sum_zero]

/-- A closed walk of odd length: a NOT on every link is no relabelling of no NOTs. -/
theorem odd_loop_not_relabelling {a : V} (w : Walk src tgt a a) (hodd : (wlen w : ZMod 2) = 1) :
    ¬ ∃ r : V → ZMod 2, (fun _ => (1 : ZMod 2)) = relabel (src := src) (tgt := tgt) r (fun _ => 0) := by
  rintro ⟨r, hr⟩
  have h := relabel_closed (src := src) (tgt := tgt) r (fun _ => (0 : ZMod 2)) w
  rw [← hr, ones_sum, hodd, sum_zero] at h
  exact absurd h (by decide)

/-- The links that cross the edge of a set (indicator `r`): sign `r src + r tgt`. -/
def edgePattern (src tgt : E → V) (r : V → ZMod 2) : E → ZMod 2 := fun e => r (src e) + r (tgt e)

/-- Every closed walk crosses the edge of any set an even number of times. -/
theorem edge_closed_zero (r : V → ZMod 2) {a : V} (w : Walk src tgt a a) :
    w.sum (edgePattern src tgt r) = 0 := by
  have := relabel_closed (src := src) (tgt := tgt) r (fun _ => (0 : ZMod 2)) w
  have e : relabel (src := src) (tgt := tgt) r (fun _ => (0 : ZMod 2)) = edgePattern src tgt r := by
    funext x; simp [relabel, edgePattern]
  rw [e] at this; rw [this, sum_zero]

theorem edge_even (r : V → ZMod 2) :
    edgePattern src tgt r = relabel (src := src) (tgt := tgt) r (fun _ => 0) := by
  funext x; simp [relabel, edgePattern]

/-- A seam: flipped links crossed an odd number of times by a closed walk are no edge. -/
theorem seam_odd (s : E → ZMod 2) {a : V} (w : Walk src tgt a a) (hodd : w.sum s = 1) :
    ¬ ∃ r : V → ZMod 2, s = edgePattern src tgt r := by
  rintro ⟨r, rfl⟩
  rw [edge_closed_zero] at hodd
  exact absurd hodd (by decide)


/-! ### Arcs: the sign per turning back -/

section Arcs
variable {A : Type} (rev : A → A) (hrev : ∀ a, rev (rev a) = a)

/-- The net of arcs; a link is a step `(a, a')`. -/
def sA : A × A → A := Prod.fst
def tA : A × A → A := Prod.snd

open Classical in
/-- The map's sign: `1` (minus) on a turning back, `0` on any other step. -/
noncomputable def sigma (a : A × A) : ZMod 2 := if a.2 = rev a.1 then 1 else 0

include hrev in
/-- A turn back once at a place and then a loop through it has sign 1: no relabelling removes it. -/
theorem turning_back_not_relabelling (a c : A) (hc : c ≠ a) (hac : a ≠ rev c) :
    ¬ ∃ r : A → ZMod 2, sigma rev = relabel (src := sA) (tgt := tA) r (fun _ => 0) := by
  rintro ⟨r, hr⟩
  let w : Walk (sA : A × A → A) tA a a :=
    .fwd (a, rev a) (.fwd (rev a, c) (.fwd (c, a) (.nil a)))
  have h := relabel_closed (src := sA) (tgt := tA) r (fun _ => (0 : ZMod 2)) w
  rw [← hr] at h
  have h1 : (w.sum (sigma rev)) = 1 := by
    simp only [w, Walk.sum, sigma, tA]
    have : ¬ c = a := hc
    have h2 : ¬ a = rev c := hac
    simp [hrev a, this, h2]
  rw [h1, sum_zero] at h
  exact absurd h (by decide)

/-- Steps that are not reversals: the map's sign is 0 round every closed walk, a NOT on every
step is its length. They differ on every closed walk of odd length that never turns back. -/
theorem transmissions_even {a : A}
    (w : Walk (src := fun p : {p : A × A // p.2 ≠ rev p.1} => p.1.1)
      (tgt := fun p => p.1.2) a a) :
    w.sum (fun p => sigma rev p.1) = 0 ∧
      w.sum (fun _ => (1 : ZMod 2)) = (wlen w : ZMod 2) := by
  refine ⟨sum_of_zero _ ?_ w, ones_sum w⟩
  intro p
  simp [sigma, p.2]

end Arcs

end TopDown.Bridge.SeamAndEdge
