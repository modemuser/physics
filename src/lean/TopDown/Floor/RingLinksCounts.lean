import TopDown.Floor.RingLinks

/-!
# Two steps of BOT-199 and BOT-200 that were by hand, now counted (RingLinks) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-199, BOT-200
**Shows:**
- (BOT-199, by hand: a set-only or clear-only entry can never move an even ring's pattern.) `erase_cannot_move` and `write_cannot_move`: in an even ring, a lap later the lap stream under an erase entry (`boolean map`, only clears) or under a write entry (`complement boolean map`, only sets) is either the old lap stream.
- (BOT-200, by hand: the transfer of whole counts when the source ring is complemented as well.) `ringStep_compl`, `ringStep_iterate_compl`: complementing every node of a ring of NOTs commutes with a tick, so the source ring's stream at a node is flipped.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.RingLinksCounts

open TopDown.Floor.RingClocks TopDown.Floor.RingLinks Function Fin.CommRing

variable {m : ℕ}

/-! ## 1. Clear-only and set-only entries cannot move an even ring's pattern -/

/-- Gate 0's value over the `N` ticks `t, …, t + N - 1`: the ring's pattern, slot by slot. -/
def lapStream (g : Bool → Bool → Bool) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    Fin (m + 1) → Bool :=
  fun j => entryRun g f x (t + j.val) 0

/-- The number of ones in a lap's stream. -/
def ones (a : Fin (m + 1) → Bool) : ℕ := (Finset.univ.filter fun j => a j = true).card

/-- Permuting the slots keeps the count of ones. -/
lemma ones_perm (a : Fin (m + 1) → Bool) (σ : Equiv.Perm (Fin (m + 1))) :
    ones (fun j => a (σ j)) = ones a := by
  unfold ones
  exact Finset.card_equiv σ (by intro i; simp)

/-- Below another stream, with as many ones: equal. -/
lemma eq_of_le_of_ones (a b : Fin (m + 1) → Bool) (hle : ∀ j, b j = true → a j = true)
    (hc : ones a ≤ ones b) : b = a := by
  have hsub : (Finset.univ.filter fun j => b j = true) ⊆ (Finset.univ.filter fun j => a j = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hle j hj
  have heq := Finset.eq_of_subset_of_card_le hsub hc
  funext j
  have := Finset.ext_iff.1 heq j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  cases hb : b j <;> cases ha : a j <;> simp_all

/-- **A clear-only entry cannot move an even ring's pattern.** Under an erase entry (`NOR`) in an even
ring, if the lap stream a lap later is the old one with its slots permuted (a rotation is a phase
move), then it IS the old one. -/
theorem erase_cannot_move (he : Even (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ)
    (σ : Equiv.Perm (Fin (m + 1)))
    (h : ∀ j, lapStream eraseE f x (t + (m + 1)) j = lapStream eraseE f x t (σ j)) :
    lapStream eraseE f x (t + (m + 1)) = lapStream eraseE f x t := by
  have hle : ∀ j, lapStream eraseE f x (t + (m + 1)) j = true → lapStream eraseE f x t j = true := by
    intro j hj
    unfold lapStream at hj ⊢
    rw [show t + (m + 1) + j.val = (t + j.val) + (m + 1) by ring, erase_lap he] at hj
    cases h1 : entryRun eraseE f x (t + j.val) 0 <;> simp_all
  have hb : lapStream eraseE f x (t + (m + 1)) = fun j => lapStream eraseE f x t (σ j) := funext h
  apply eq_of_le_of_ones _ _ hle
  rw [hb, ones_perm]

/-- **A set-only entry cannot move an even ring's pattern** (the same with the roles of the two
streams swapped: now the new stream is above the old one). -/
theorem write_cannot_move (he : Even (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ)
    (σ : Equiv.Perm (Fin (m + 1)))
    (h : ∀ j, lapStream writeE f x (t + (m + 1)) j = lapStream writeE f x t (σ j)) :
    lapStream writeE f x (t + (m + 1)) = lapStream writeE f x t := by
  have hle : ∀ j, lapStream writeE f x t j = true → lapStream writeE f x (t + (m + 1)) j = true := by
    intro j hj
    unfold lapStream at hj ⊢
    rw [show t + (m + 1) + j.val = (t + j.val) + (m + 1) by ring, write_lap he]
    simp [hj]
  have hb : lapStream writeE f x (t + (m + 1)) = fun j => lapStream writeE f x t (σ j) := funext h
  -- the old stream is below the new one, which has as many ones: they are equal
  have hc : ones (lapStream writeE f x (t + (m + 1))) = ones (lapStream writeE f x t) := by
    rw [hb, ones_perm]
  exact (eq_of_le_of_ones _ _ hle (le_of_eq hc)).symm

/-- The contrast: a flip entry fed `f = 1 at ticks 2, 4, 6` on a ring of 4 started `1000` turns the lap
stream `1100` into `1001`, a rotation of it that is not equal to it. -/
theorem flip_can_move_example :
    let f : ℕ → Bool := fun t => decide (t = 2 ∨ t = 4 ∨ t = 6)
    let x : Fin 4 → Bool := fun i => decide (i = 0)
    lapStream flipE f x 0 = ![true, true, false, false] ∧
    lapStream flipE f x 4 = ![true, false, false, true] := by
  intro f x
  constructor <;> funext j <;> fin_cases j <;> decide

/-! ## 2. Transfer of whole counts between NAND / OR entries and the erase entry -/

/-- Complementing every gate of a ring of NOTs commutes with a tick. -/
theorem ringStep_compl (u : Fin (m + 1) → Bool) : ringStep (TopDown.Floor.RingLinks.compl u) = TopDown.Floor.RingLinks.compl (ringStep u) := by
  funext i; simp only [ringStep, TopDown.Floor.RingLinks.compl, TopDown.Floor.RingClocks.nor]
  generalize u (i - 1) = b; cases b <;> rfl

theorem ringStep_iterate_compl (u : Fin (m + 1) → Bool) (t : ℕ) :
    ringStep^[t] (TopDown.Floor.RingLinks.compl u) = TopDown.Floor.RingLinks.compl (ringStep^[t] u) := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ringStep_compl, ih]

lemma compl_compl (x : Fin (m + 1) → Bool) : TopDown.Floor.RingLinks.compl (TopDown.Floor.RingLinks.compl x) = x := by
  funext i; simp [TopDown.Floor.RingLinks.compl]

/-- The stream a source ring of NOTs sends from its gate `j`, from the start `u`. -/
def srcStream {n : ℕ} (u : Fin (n + 1) → Bool) (j : Fin (n + 1)) (t : ℕ) : Bool :=
  (ringStep^[t] u) j

lemma srcStream_compl {n : ℕ} (u : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    srcStream (TopDown.Floor.RingLinks.compl u) j = fun t => !(srcStream u j t) := by
  funext t; simp [srcStream, ringStep_iterate_compl, TopDown.Floor.RingLinks.compl]

/-- The one-step identity along a whole run: a NAND entry on the complemented target fed `f` is, tick
by tick, the complement of an erase entry fed `NOT f`. -/
theorem nand_run_is_erase (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun writeE f (TopDown.Floor.RingLinks.compl x) t = TopDown.Floor.RingLinks.compl (entryRun eraseE (fun s => !f s) x t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [entryRun, ih, nand_entry_is_erase]

/-- An OR entry on the complemented target fed `f` is, tick by tick, the complement of an erase entry
fed `f`. -/
theorem or_run_is_erase (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun orE f (TopDown.Floor.RingLinks.compl x) t = TopDown.Floor.RingLinks.compl (entryRun eraseE f x t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [entryRun, ih, or_entry_is_erase]

/-- **Source complemented as well.** A NAND entry on the complemented target fed by a complemented
source ring is the complement of the erase entry fed by the source ring itself. -/
theorem nand_chain_is_erase {n : ℕ} (x : Fin (m + 1) → Bool) (u : Fin (n + 1) → Bool) (j : Fin (n + 1))
    (t : ℕ) :
    entryRun writeE (srcStream (TopDown.Floor.RingLinks.compl u) j) (TopDown.Floor.RingLinks.compl x) t = TopDown.Floor.RingLinks.compl (entryRun eraseE (srcStream u j) x t) := by
  rw [nand_run_is_erase, srcStream_compl]
  simp

section counts

variable {n : ℕ}

/-- The number of pairs (target start, source start) whose run, read through `r`, has property `P`. -/
def pairCount (P : (Fin (m + 1) → Bool) → Bool)
    (r : (Fin (m + 1) → Bool) → (Fin (n + 1) → Bool) → (Fin (m + 1) → Bool)) : ℕ :=
  (Finset.univ.filter fun p : (Fin (m + 1) → Bool) × (Fin (n + 1) → Bool) => P (r p.1 p.2) = true).card

/-- **NAND against erase, whole counts.** The pairs of starts whose NAND run (fed by the source's gate
`j`) has `P` at tick `t` are as many as those whose erase run, complemented, has `P`. -/
theorem nand_count_eq_erase_count (j : Fin (n + 1)) (t : ℕ) (P : (Fin (m + 1) → Bool) → Bool) :
    pairCount P (fun x u => entryRun writeE (srcStream u j) x t) =
      pairCount P (fun x u => TopDown.Floor.RingLinks.compl (entryRun eraseE (srcStream u j) x t)) := by
  unfold pairCount
  refine Finset.card_nbij' (fun p => (TopDown.Floor.RingLinks.compl p.1, TopDown.Floor.RingLinks.compl p.2)) (fun p => (TopDown.Floor.RingLinks.compl p.1, TopDown.Floor.RingLinks.compl p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have := nand_chain_is_erase (TopDown.Floor.RingLinks.compl p.1) (TopDown.Floor.RingLinks.compl p.2) j t
    rw [compl_compl, compl_compl] at this
    rw [← this]; exact hp
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have := nand_chain_is_erase p.1 p.2 j t
    rw [this]; exact hp
  · intro p _; simp [compl_compl]
  · intro p _; simp [compl_compl]

/-- **OR against erase, whole counts.** Complementing the target start alone is the bijection. -/
theorem or_count_eq_erase_count (j : Fin (n + 1)) (t : ℕ) (P : (Fin (m + 1) → Bool) → Bool) :
    pairCount P (fun x u => entryRun orE (srcStream u j) x t) =
      pairCount P (fun x u => TopDown.Floor.RingLinks.compl (entryRun eraseE (srcStream u j) x t)) := by
  unfold pairCount
  refine Finset.card_nbij' (fun p => (TopDown.Floor.RingLinks.compl p.1, p.2)) (fun p => (TopDown.Floor.RingLinks.compl p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have := or_run_is_erase (srcStream p.2 j) (TopDown.Floor.RingLinks.compl p.1) t
    rw [compl_compl] at this
    rw [← this]; exact hp
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have := or_run_is_erase (srcStream p.2 j) p.1 t
    rw [this]; exact hp
  · intro p _; simp [compl_compl]
  · intro p _; simp [compl_compl]

/-- **Complementing the source changes no count**: the source starts are all there are. -/
theorem source_complement_same_count (j : Fin (n + 1)) (t : ℕ) (P : (Fin (m + 1) → Bool) → Bool) :
    pairCount P (fun x u => entryRun eraseE (srcStream (TopDown.Floor.RingLinks.compl u) j) x t) =
      pairCount P (fun x u => entryRun eraseE (srcStream u j) x t) := by
  unfold pairCount
  refine Finset.card_nbij' (fun p => (p.1, TopDown.Floor.RingLinks.compl p.2)) (fun p => (p.1, TopDown.Floor.RingLinks.compl p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [compl_compl]; exact hp
  · intro p _; simp [compl_compl]
  · intro p _; simp [compl_compl]

/-- **The three entries agree.** For a property `P` of the target's state that does not change when
every gate is complemented, erase, NAND and OR entries have the same count of (target start, source
start) pairs, at every tick and for every gate of the source. -/
theorem three_counts_agree (j : Fin (n + 1)) (t : ℕ) (P : (Fin (m + 1) → Bool) → Bool)
    (hP : ∀ y, P (TopDown.Floor.RingLinks.compl y) = P y) :
    pairCount P (fun x u => entryRun writeE (srcStream u j) x t) =
        pairCount P (fun x u => entryRun eraseE (srcStream u j) x t) ∧
      pairCount P (fun x u => entryRun orE (srcStream u j) x t) =
        pairCount P (fun x u => entryRun eraseE (srcStream u j) x t) := by
  have e : pairCount P (fun x u => TopDown.Floor.RingLinks.compl (entryRun eraseE (srcStream u j) x t)) =
      pairCount P (fun x u => entryRun eraseE (srcStream u j) x t) := by
    unfold pairCount; simp only [hP]
  exact ⟨(nand_count_eq_erase_count j t P).trans e, (or_count_eq_erase_count j t P).trans e⟩

end counts

end TopDown.Floor.RingLinksCounts
