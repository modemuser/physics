import Mathlib
import TopDown.Rule.RuleForms

/-!
# When the place's scattering and the turn-round commute: exactly on nets of one or two places (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-023
**Shows:**
- Formalises top-down statements including p_turn, turn_cellScatter_sub, twoEnded_symm, commute_iff, commute_of_one_link, twoEnded_ends_all.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.ScatterTurnCommute
open TopDown.Rule.RuleForms

open Finset TopDown.Charge.LightStreams TopDown.Rule.RuleInTime

set_option linter.unusedSectionVars false

section Commute

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
variable (N : Net V L)

/-- BOTTOM. What arrives at `v` after every link is turned round is what left `v` before. -/
lemma p_turn (f : L → ℝ) (v : V) :
    N.p (turn N f) v = ∑ g ∈ univ.filter (fun g => N.src g = v), f g := by
  unfold Net.p turn
  exact N.sum_in_rev f v

/-- BOTTOM. The gap between turning after scattering and scattering after turning, on a link
`e`: `2/q` times what arrived where `e` starts less what left where `e` ends. -/
lemma turn_cellScatter_sub (q : ℕ) (f : L → ℝ) (e : L) :
    turn N (cellScatter N q f) e - cellScatter N q (turn N f) e =
      (2 / (q : ℝ)) * (N.p f (N.src e) - ∑ g ∈ univ.filter (fun g => N.src g = N.dst e), f g) := by
  simp only [turn, cellScatter, N.dst_rev, p_turn]
  ring

/-- The condition on the net: every link that arrives where a link `e` starts comes from where
`e` ends. -/
def TwoEnded : Prop := ∀ e g, N.dst g = N.src e → N.src g = N.dst e

/-- BOTTOM. The condition read the other way: every link leaving where `e` ends goes to where `e`
starts. -/
lemma twoEnded_symm (h : TwoEnded N) (e g : L) (hg : N.src g = N.dst e) : N.dst g = N.src e := by
  have := h (N.rev e) (N.rev g) (by rw [N.dst_rev, N.src_rev, hg])
  rwa [N.src_rev, N.dst_rev] at this

/-- BOTTOM. For `q ≥ 1`, on any finite net, the place's scattering and the turn-round commute
for every set of amounts exactly when every link arriving where a link `e` starts comes from
where `e` ends. Regularity is not needed. -/
theorem commute_iff (q : ℕ) (hq : 1 ≤ q) :
    (∀ f, turn N (cellScatter N q f) = cellScatter N q (turn N f)) ↔ TwoEnded N := by
  have hq0 : (2 / (q : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  constructor
  · intro hc e g hg
    by_contra hne
    have h := turn_cellScatter_sub N q (fun x => if x = g then 1 else 0) e
    rw [hc, sub_self] at h
    have hl : N.p (fun x => if x = g then (1 : ℝ) else 0) (N.src e) = 1 := by
      unfold Net.p; rw [Finset.sum_ite_eq']; simp [hg]
    have hr : ∑ x ∈ univ.filter (fun x => N.src x = N.dst e),
        (if x = g then (1 : ℝ) else 0) = 0 := by
      rw [Finset.sum_ite_eq']; simp [hne]
    rw [hl, hr] at h
    simp at h
    exact hq0 h.symm
  · intro h f
    funext e
    have hs : univ.filter (fun g => N.dst g = N.src e) =
        univ.filter (fun g => N.src g = N.dst e) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h e g, twoEnded_symm N h e g⟩
    have hd := turn_cellScatter_sub N q f e
    unfold Net.p at hd
    rw [hs, sub_self, mul_zero] at hd
    exact sub_eq_zero.1 hd

/-- BOTTOM. With one link a place (`q = 1`), the scattering and the turn always commute: the
one link arriving where `e` starts is `e` turned round, which comes from where `e` ends. -/
theorem commute_of_one_link
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = 1) :
    ∀ f, turn N (cellScatter N 1 f) = cellScatter N 1 (turn N f) := by
  rw [commute_iff N 1 le_rfl]
  intro e g hg
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (hdeg (N.src e))
  have h1 : g ∈ univ.filter (fun e' => N.dst e' = N.src e) := by simp [hg]
  have h2 : N.rev e ∈ univ.filter (fun e' => N.dst e' = N.src e) := by simp [N.dst_rev]
  rw [hx, Finset.mem_singleton] at h1 h2
  rw [h1, ← h2, N.src_rev]

/-- BOTTOM. On a connected net (a set of places that holds the start of every link ending in it,
and is not empty, is all places), if the condition holds then the two ends of any link are all
the places. -/
lemma twoEnded_ends_all
    (hconn : ∀ S : Finset V, S.Nonempty → (∀ e, N.dst e ∈ S → N.src e ∈ S) → S = Finset.univ)
    (h : TwoEnded N) (e : L) : ({N.src e, N.dst e} : Finset V) = Finset.univ := by
  apply hconn _ ⟨N.src e, by simp⟩
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
  rcases hg with hg | hg
  · exact Or.inr (h e g hg)
  · left
    have := h (N.rev e) g (by rw [N.src_rev, hg])
    rwa [N.dst_rev] at this

/-- BOTTOM. On a connected net with three or more places, for any `q ≥ 1`, the place's
scattering and the turn-round do not commute. -/
theorem not_commute_of_three (q : ℕ) (hq : 1 ≤ q)
    (hconn : ∀ S : Finset V, S.Nonempty → (∀ e, N.dst e ∈ S → N.src e ∈ S) → S = Finset.univ)
    (h3 : 3 ≤ Fintype.card V) :
    ¬ ∀ f, turn N (cellScatter N q f) = cellScatter N q (turn N f) := by
  rw [commute_iff N q hq]
  intro h
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  obtain ⟨u, -⟩ := hne
  by_cases hL : Nonempty L
  · obtain ⟨e⟩ := hL
    have hall := twoEnded_ends_all N hconn h e
    have hc := Finset.card_le_two (a := N.src e) (b := N.dst e)
    rw [hall, Finset.card_univ] at hc
    omega
  · have hall := hconn {u} ⟨u, by simp⟩ (fun e _ => (hL ⟨e⟩).elim)
    have hc : Fintype.card V = 1 := by
      rw [← Finset.card_univ, ← hall, Finset.card_singleton]
    omega

/-- BOTTOM. On a connected net, for any `q ≥ 1`, the two commute exactly when the net is one
place, or two places with every link running from one to the other (no link from a place to
itself). -/
theorem connected_commute_iff (q : ℕ) (hq : 1 ≤ q)
    (hconn : ∀ S : Finset V, S.Nonempty → (∀ e, N.dst e ∈ S → N.src e ∈ S) → S = Finset.univ) :
    (∀ f, turn N (cellScatter N q f) = cellScatter N q (turn N f)) ↔
      (Fintype.card V ≤ 1 ∨ (Fintype.card V = 2 ∧ ∀ e, N.src e ≠ N.dst e)) := by
  rw [commute_iff N q hq]
  constructor
  · intro h
    by_cases h1 : Fintype.card V ≤ 1
    · exact Or.inl h1
    · right
      have h3 : ¬ 3 ≤ Fintype.card V := by
        intro h3
        exact not_commute_of_three N q hq hconn h3 ((commute_iff N q hq).2 h)
      refine ⟨by omega, fun e he => ?_⟩
      have hall := twoEnded_ends_all N hconn h e
      rw [he, Finset.pair_eq_singleton] at hall
      have : Fintype.card V = 1 := by
        rw [← Finset.card_univ, ← hall, Finset.card_singleton]
      omega
  · rintro (h1 | ⟨h2, hloop⟩) e g hg
    · exact Fintype.card_le_one_iff.1 h1 _ _
    · -- two places, no loops: src e, dst e are the two; g ends at src e so starts at the other
      have hne := hloop e
      have hall : ({N.src e, N.dst e} : Finset V) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hne, h2]
      have hgs : N.src g ∈ ({N.src e, N.dst e} : Finset V) := by rw [hall]; exact mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgs
      rcases hgs with hgs | hgs
      · exact absurd (hgs.trans hg.symm) (hloop g)
      · exact hgs

end Commute

/-- BOTTOM. The parent's ring of three places, again from the general theorem: a link
arriving at place `0` from place `2` while link `(0, true)` runs from `0` to `1`. -/
theorem not_commute_ring3 :
    ¬ ∀ f, turn ring3 (cellScatter ring3 2 f) = cellScatter ring3 2 (turn ring3 f) := by
  rw [commute_iff ring3 2 (by norm_num)]
  intro h
  have := h (0, true) (2, true) (by decide)
  revert this; decide

end TopDown.Rule.ScatterTurnCommute
