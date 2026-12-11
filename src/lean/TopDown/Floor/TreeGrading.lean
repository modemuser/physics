import Mathlib
import TopDown.Floor.NorNets

/-!
# A net with no directed loop can be graded; E8's tree in its 128 orientations (box of BOT-206) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-206
**Shows:**
- `NoLoop adj`: no walk of one or more arrows leads from a node back to itself (plain meaning).
- `exists_grading`: if `NoLoop adj`, there is a grade `r : V → ℕ` with `r u < r v` along every arrow and `r v < Fintype.card V` for every node (the grade of a node is the number of nodes that have a walk to it).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.TreeGrading
open TopDown.Floor.NorNets

open Function

section general

variable {V : Type*} [Fintype V]

/-- No walk of one or more arrows leads from a gate back to itself. -/
def NoLoop (adj : V → V → Bool) : Prop :=
  ∀ v, ¬ Relation.TransGen (fun a b => adj a b = true) v v

open Classical in
/-- The grade of a gate: how many gates have a walk of arrows to it. -/
noncomputable def ancCount (adj : V → V → Bool) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => Relation.TransGen (fun a b => adj a b = true) w v)).card

/-- **Grading** (textbook): a net with no directed loop can be graded so that every arrow goes up
and every grade is below the number of gates. -/
theorem exists_grading (adj : V → V → Bool) (h : NoLoop adj) :
    ∃ r : V → ℕ, (∀ u v, adj u v = true → r u < r v) ∧ ∀ v, r v < Fintype.card V := by
  classical
  refine ⟨ancCount adj, fun u v huv => ?_, fun v => ?_⟩
  · unfold ancCount
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.TransGen.single huv
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h u
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact Relation.TransGen.tail hw huv
  · unfold ancCount
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    refine ⟨v, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h v

/-- A NOR net with no directed loop: after `card V` ticks every start is at the same state. -/
theorem settles_of_noLoop (adj : V → V → Bool) (h : NoLoop adj) (x y : V → Bool) :
    (norNet adj)^[Fintype.card V] x = (norNet adj)^[Fintype.card V] y := by
  obtain ⟨r, hr, hK⟩ := exists_grading adj h
  exact settles_same adj r hr _ hK x y

/-- ... that state is still, and it is the only still state. -/
theorem one_still_of_noLoop (adj : V → V → Bool) (h : NoLoop adj) (x : V → Bool) :
    norNet adj ((norNet adj)^[Fintype.card V] x) = (norNet adj)^[Fintype.card V] x ∧
      ∀ z, norNet adj z = z → z = (norNet adj)^[Fintype.card V] x := by
  obtain ⟨r, hr, hK⟩ := exists_grading adj h
  exact ⟨settles adj r hr _ hK x, fun z hz => one_still adj r hr _ hK x z hz⟩

end general

/-! ## E8's tree and its 128 orientations -/

/-- The seven links of the tree: the chain 0-1-2-3-4-5-6 and place 7 hanging on place 4. -/
def treeEnds : Fin 7 → Fin 8 × Fin 8 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (4, 7)]

/-- The arrows when link `i` is pointed from its first end to its second if `o i`, else the other
way. -/
def orient (o : Fin 7 → Bool) : Fin 8 → Fin 8 → Bool := fun u v =>
  decide (∃ i : Fin 7, (o i = true ∧ (treeEnds i).1 = u ∧ (treeEnds i).2 = v) ∨
    (o i = false ∧ (treeEnds i).2 = u ∧ (treeEnds i).1 = v))

/-- **128 ways to direct the seven links.** -/
theorem orient_count : Fintype.card (Fin 7 → Bool) = 128 := by simp

/-- Link `i`, as pointed by `q`, is an arrow from its first to its second end exactly when
`q i` (the seven links are different places-pairs, checked for all 128 pointings). -/
theorem orient_link : ∀ q : Fin 7 → Bool, ∀ i : Fin 7,
    orient q (treeEnds i).1 (treeEnds i).2 = q i := by
  decide +kernel

/-- They are 128 different nets of arrows. -/
theorem orient_injective : Injective orient := by
  intro o p h
  funext i
  rw [← orient_link o i, ← orient_link p i, h]

/-- The relaxation grade: seven rounds of "one more than the largest grade among the gates
pointing here" (0 where nothing points). -/
def step (o : Fin 7 → Bool) (g : Fin 8 → ℕ) : Fin 8 → ℕ :=
  fun v => (Finset.univ.filter (fun u => orient o u v = true)).sup (fun u => g u + 1)

/-- The grade of each gate in the orientation `o`. -/
def grade (o : Fin 7 → Bool) : Fin 8 → ℕ := (step o)^[7] (fun _ => 0)

/-- For all 128 orientations the grade goes up along every arrow and is below 7. -/
theorem orient_graded : ∀ o : Fin 7 → Bool,
    (∀ u v, orient o u v = true → grade o u < grade o v) ∧ ∀ v, grade o v < 7 := by
  decide +kernel

/-- Any grading with arrows going up shows there is no directed loop. -/
theorem noLoop_of_grading {V : Type*} (adj : V → V → Bool) (r : V → ℕ)
    (hr : ∀ u v, adj u v = true → r u < r v) : NoLoop adj := by
  intro v hv
  have : ∀ a b, Relation.TransGen (fun a b => adj a b = true) a b → r a < r b := by
    intro a b hab
    induction hab with
    | single h => exact hr _ _ h
    | tail _ h ih => exact lt_trans ih (hr _ _ h)
  exact lt_irrefl _ (this v v hv)

/-- Each of the 128 orientations has no directed loop. -/
theorem orient_noLoop (o : Fin 7 → Bool) : NoLoop (orient o) :=
  noLoop_of_grading _ (grade o) (orient_graded o).1

/-- Every orientation: after 7 ticks every start is at the same state. -/
theorem orient_settles (o : Fin 7 → Bool) (x y : Fin 8 → Bool) :
    (norNet (orient o))^[7] x = (norNet (orient o))^[7] y :=
  settles_same _ (grade o) (orient_graded o).1 7 (orient_graded o).2 x y

/-- ... that state is still, and it is the only still state. -/
theorem orient_one_still (o : Fin 7 → Bool) (x : Fin 8 → Bool) :
    norNet (orient o) ((norNet (orient o))^[7] x) = (norNet (orient o))^[7] x ∧
      ∀ z, norNet (orient o) z = z → z = (norNet (orient o))^[7] x :=
  ⟨settles _ (grade o) (orient_graded o).1 7 (orient_graded o).2 x,
    fun z hz => one_still _ (grade o) (orient_graded o).1 7 (orient_graded o).2 x z hz⟩

end TopDown.Floor.TreeGrading
