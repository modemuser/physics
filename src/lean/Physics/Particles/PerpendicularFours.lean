import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Tick.MeetingsOfTwo
import Physics.SpaceTime.ATowerAtEveryPixel

/-!
# Perpendicular Fours (`PerpendicularFours`)

**Records:** CRY-1662
**Shows:**
- Proves the main results (dotV8_toV8_p6, ofV8_toV8_p6, toV8_ofV8_p6, mulE8V8_eq, orthV8_eq, negV8_eq, orthV8_symm, rlV8_p6_nodup) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.PerpendicularFours

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot (Vec8 Mat8 V8 toV8 ofV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind y5 c5Tick)
open Physics.Tick.MeetingsOfTwo (bDay)
open Physics.SpaceTime.ATowerAtEveryPixel (rl_iff_pair_two)

private lemma dotV8_toV8_p6 (a b : Vec8) : dotV8 (toV8 a) (toV8 b) = a ⬝ᵥ b := by
  simp only [dotV8, toV8, dotProduct, Fin.sum_univ_eight]

private lemma ofV8_toV8_p6 (v : Vec8) : ofV8 (toV8 v) = v := by
  ext i; fin_cases i <;> rfl

private lemma toV8_ofV8_p6 (u : V8) : toV8 (ofV8 u) = u := by
  cases u; rfl

private def mulE8V8 (u : V8) : V8 :=
  ⟨2 * u.x0 - u.x2, 2 * u.x1 - u.x3, -u.x0 + 2 * u.x2 - u.x3,
   -u.x1 - u.x2 + 2 * u.x3 - u.x4, -u.x3 + 2 * u.x4 - u.x5,
   -u.x4 + 2 * u.x5 - u.x6, -u.x5 + 2 * u.x6 - u.x7, -u.x6 + 2 * u.x7⟩

private lemma mulE8V8_eq (a : Vec8) : mulE8V8 (toV8 a) = toV8 (E8 *ᵥ a) := by
  have hE8 : ∀ i j : Fin 8, E8 i j =
      (!![ 2,  0, -1,  0,  0,  0,  0,  0;
           0,  2,  0, -1,  0,  0,  0,  0;
          -1,  0,  2, -1,  0,  0,  0,  0;
           0, -1, -1,  2, -1,  0,  0,  0;
           0,  0,  0, -1,  2, -1,  0,  0;
           0,  0,  0,  0, -1,  2, -1,  0;
           0,  0,  0,  0,  0, -1,  2, -1;
           0,  0,  0,  0,  0,  0, -1,  2] : Matrix (Fin 8) (Fin 8) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  unfold mulE8V8 toV8
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE8, V8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

private def orthV8 (u v : V8) : Bool :=
  dotV8 u (mulE8V8 v) == 0

private lemma orthV8_eq (a b : Vec8) : orthV8 (toV8 a) (toV8 b) = decide (pair a b = 0) := by
  unfold orthV8 pair
  rw [mulE8V8_eq, dotV8_toV8_p6]
  rfl

private def negV8 (u : V8) : V8 :=
  ⟨-u.x0, -u.x1, -u.x2, -u.x3, -u.x4, -u.x5, -u.x6, -u.x7⟩

private lemma negV8_eq (a : Vec8) : negV8 (toV8 a) = toV8 (-a) := rfl

private lemma orthV8_symm (u v : V8) : orthV8 u v = orthV8 v u := by
  have ht : E8ᵀ = E8 := by decide
  rw [← toV8_ofV8_p6 u, ← toV8_ofV8_p6 v, orthV8_eq, orthV8_eq]
  have hs : pair (ofV8 u) (ofV8 v) = pair (ofV8 v) (ofV8 u) := by
    unfold pair
    calc ofV8 u ⬝ᵥ (E8 *ᵥ ofV8 v) = (ofV8 u ᵥ* E8) ⬝ᵥ ofV8 v := by rw [Matrix.dotProduct_mulVec]
      _ = (ofV8 u ᵥ* E8ᵀ) ⬝ᵥ ofV8 v := by rw [ht]
      _ = (E8 *ᵥ ofV8 u) ⬝ᵥ ofV8 v := by rw [Matrix.vecMul_transpose]
      _ = ofV8 v ⬝ᵥ (E8 *ᵥ ofV8 u) := by rw [dotProduct_comm]
  rw [hs]

/-- Canonical `120` positive `E_8` root lines in `V8` coordinates (`{±r}`). -/
def pos120V8 : List V8 :=
  [⟨0, 0, 0, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 1, 1⟩,
  ⟨0, 0, 0, 0, 0, 1, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 1, 1, 0⟩,
  ⟨0, 0, 0, 0, 0, 1, 1, 1⟩,
  ⟨0, 0, 0, 0, 1, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 1, 1, 0, 0⟩,
  ⟨0, 0, 0, 0, 1, 1, 1, 0⟩,
  ⟨0, 0, 0, 0, 1, 1, 1, 1⟩,
  ⟨0, 0, 0, 1, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 1, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 1, 1, 0, 0⟩,
  ⟨0, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨0, 0, 0, 1, 1, 1, 1, 1⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨0, 0, 1, 1, 1, 0, 0, 0⟩,
  ⟨0, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨0, 0, 1, 1, 1, 1, 1, 0⟩,
  ⟨0, 0, 1, 1, 1, 1, 1, 1⟩,
  ⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 0, 1, 0, 0, 0, 0⟩,
  ⟨0, 1, 0, 1, 1, 0, 0, 0⟩,
  ⟨0, 1, 0, 1, 1, 1, 0, 0⟩,
  ⟨0, 1, 0, 1, 1, 1, 1, 0⟩,
  ⟨0, 1, 0, 1, 1, 1, 1, 1⟩,
  ⟨0, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨0, 1, 1, 1, 1, 0, 0, 0⟩,
  ⟨0, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨0, 1, 1, 1, 1, 1, 1, 0⟩,
  ⟨0, 1, 1, 1, 1, 1, 1, 1⟩,
  ⟨0, 1, 1, 2, 1, 0, 0, 0⟩,
  ⟨0, 1, 1, 2, 1, 1, 0, 0⟩,
  ⟨0, 1, 1, 2, 1, 1, 1, 0⟩,
  ⟨0, 1, 1, 2, 1, 1, 1, 1⟩,
  ⟨0, 1, 1, 2, 2, 1, 0, 0⟩,
  ⟨0, 1, 1, 2, 2, 1, 1, 0⟩,
  ⟨0, 1, 1, 2, 2, 1, 1, 1⟩,
  ⟨0, 1, 1, 2, 2, 2, 1, 0⟩,
  ⟨0, 1, 1, 2, 2, 2, 1, 1⟩,
  ⟨0, 1, 1, 2, 2, 2, 2, 1⟩,
  ⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨1, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨1, 0, 1, 1, 0, 0, 0, 0⟩,
  ⟨1, 0, 1, 1, 1, 0, 0, 0⟩,
  ⟨1, 0, 1, 1, 1, 1, 0, 0⟩,
  ⟨1, 0, 1, 1, 1, 1, 1, 0⟩,
  ⟨1, 0, 1, 1, 1, 1, 1, 1⟩,
  ⟨1, 1, 1, 1, 0, 0, 0, 0⟩,
  ⟨1, 1, 1, 1, 1, 0, 0, 0⟩,
  ⟨1, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨1, 1, 1, 1, 1, 1, 1, 0⟩,
  ⟨1, 1, 1, 1, 1, 1, 1, 1⟩,
  ⟨1, 1, 1, 2, 1, 0, 0, 0⟩,
  ⟨1, 1, 1, 2, 1, 1, 0, 0⟩,
  ⟨1, 1, 1, 2, 1, 1, 1, 0⟩,
  ⟨1, 1, 1, 2, 1, 1, 1, 1⟩,
  ⟨1, 1, 1, 2, 2, 1, 0, 0⟩,
  ⟨1, 1, 1, 2, 2, 1, 1, 0⟩,
  ⟨1, 1, 1, 2, 2, 1, 1, 1⟩,
  ⟨1, 1, 1, 2, 2, 2, 1, 0⟩,
  ⟨1, 1, 1, 2, 2, 2, 1, 1⟩,
  ⟨1, 1, 1, 2, 2, 2, 2, 1⟩,
  ⟨1, 1, 2, 2, 1, 0, 0, 0⟩,
  ⟨1, 1, 2, 2, 1, 1, 0, 0⟩,
  ⟨1, 1, 2, 2, 1, 1, 1, 0⟩,
  ⟨1, 1, 2, 2, 1, 1, 1, 1⟩,
  ⟨1, 1, 2, 2, 2, 1, 0, 0⟩,
  ⟨1, 1, 2, 2, 2, 1, 1, 0⟩,
  ⟨1, 1, 2, 2, 2, 1, 1, 1⟩,
  ⟨1, 1, 2, 2, 2, 2, 1, 0⟩,
  ⟨1, 1, 2, 2, 2, 2, 1, 1⟩,
  ⟨1, 1, 2, 2, 2, 2, 2, 1⟩,
  ⟨1, 1, 2, 3, 2, 1, 0, 0⟩,
  ⟨1, 1, 2, 3, 2, 1, 1, 0⟩,
  ⟨1, 1, 2, 3, 2, 1, 1, 1⟩,
  ⟨1, 1, 2, 3, 2, 2, 1, 0⟩,
  ⟨1, 1, 2, 3, 2, 2, 1, 1⟩,
  ⟨1, 1, 2, 3, 2, 2, 2, 1⟩,
  ⟨1, 1, 2, 3, 3, 2, 1, 0⟩,
  ⟨1, 1, 2, 3, 3, 2, 1, 1⟩,
  ⟨1, 1, 2, 3, 3, 2, 2, 1⟩,
  ⟨1, 1, 2, 3, 3, 3, 2, 1⟩,
  ⟨1, 2, 2, 3, 2, 1, 0, 0⟩,
  ⟨1, 2, 2, 3, 2, 1, 1, 0⟩,
  ⟨1, 2, 2, 3, 2, 1, 1, 1⟩,
  ⟨1, 2, 2, 3, 2, 2, 1, 0⟩,
  ⟨1, 2, 2, 3, 2, 2, 1, 1⟩,
  ⟨1, 2, 2, 3, 2, 2, 2, 1⟩,
  ⟨1, 2, 2, 3, 3, 2, 1, 0⟩,
  ⟨1, 2, 2, 3, 3, 2, 1, 1⟩,
  ⟨1, 2, 2, 3, 3, 2, 2, 1⟩,
  ⟨1, 2, 2, 3, 3, 3, 2, 1⟩,
  ⟨1, 2, 2, 4, 3, 2, 1, 0⟩,
  ⟨1, 2, 2, 4, 3, 2, 1, 1⟩,
  ⟨1, 2, 2, 4, 3, 2, 2, 1⟩,
  ⟨1, 2, 2, 4, 3, 3, 2, 1⟩,
  ⟨1, 2, 2, 4, 4, 3, 2, 1⟩,
  ⟨1, 2, 3, 4, 3, 2, 1, 0⟩,
  ⟨1, 2, 3, 4, 3, 2, 1, 1⟩,
  ⟨1, 2, 3, 4, 3, 2, 2, 1⟩,
  ⟨1, 2, 3, 4, 3, 3, 2, 1⟩,
  ⟨1, 2, 3, 4, 4, 3, 2, 1⟩,
  ⟨1, 2, 3, 5, 4, 3, 2, 1⟩,
  ⟨1, 3, 3, 5, 4, 3, 2, 1⟩,
  ⟨2, 2, 3, 4, 3, 2, 1, 0⟩,
  ⟨2, 2, 3, 4, 3, 2, 1, 1⟩,
  ⟨2, 2, 3, 4, 3, 2, 2, 1⟩,
  ⟨2, 2, 3, 4, 3, 3, 2, 1⟩,
  ⟨2, 2, 3, 4, 4, 3, 2, 1⟩,
  ⟨2, 2, 3, 5, 4, 3, 2, 1⟩,
  ⟨2, 2, 4, 5, 4, 3, 2, 1⟩,
  ⟨2, 3, 3, 5, 4, 3, 2, 1⟩,
  ⟨2, 3, 4, 5, 4, 3, 2, 1⟩,
  ⟨2, 3, 4, 6, 4, 3, 2, 1⟩,
  ⟨2, 3, 4, 6, 5, 3, 2, 1⟩,
  ⟨2, 3, 4, 6, 5, 4, 2, 1⟩,
  ⟨2, 3, 4, 6, 5, 4, 3, 1⟩,
  ⟨2, 3, 4, 6, 5, 4, 3, 2⟩]

private def rlV8_p6 : List V8 := rl.map toV8

private lemma rlV8_p6_nodup : rlV8_p6.Nodup := by decide +kernel

lemma pos120_spec :
    pos120V8.length = 120 ∧ pos120V8.Nodup ∧
    (∀ u ∈ pos120V8, u ∈ rlV8_p6 ∧ negV8 u ∉ pos120V8 ∧ orthV8 u u = false) ∧
    (∀ u ∈ rlV8_p6, u ∈ pos120V8 ∨ negV8 u ∈ pos120V8) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : pos120V8.all (fun u => decide (u ∈ rlV8_p6) && decide (negV8 u ∉ pos120V8) && !orthV8 u u) = true := by
      decide +kernel
    intro u hu
    have h1 := List.all_eq_true.mp h u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  · have h : rlV8_p6.all (fun u => decide (u ∈ pos120V8) || decide (negV8 u ∈ pos120V8)) = true := by
      decide +kernel
    intro u hu
    have h1 := List.all_eq_true.mp h u hu
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    exact h1

private lemma rlV8_orth_irrefl : ∀ u ∈ rlV8_p6, orthV8 u u = false := by
  intro u hu
  have h : rlV8_p6.all (fun v => !orthV8 v v) = true := by decide +kernel
  have h1 := List.all_eq_true.mp h u hu
  simpa [Bool.not_eq_true'] using h1

private def r0V8 : V8 := ⟨0, 0, 0, 0, 0, 0, 0, 1⟩

private lemma r0_mem_pos120 : r0V8 ∈ pos120V8 := by decide +kernel

/-- `k`-element pairwise orthogonal subsets of `S : Finset V8`. -/
def orthCliques (k : ℕ) (S : Finset V8) : Finset (Finset V8) :=
  (S.powersetCard k).filter fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → orthV8 a b = true

private lemma mem_orthCliques {k : ℕ} {S : Finset V8} {s : Finset V8} :
    s ∈ orthCliques k S ↔ (s ⊆ S ∧ s.card = k) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → orthV8 a b = true := by
  unfold orthCliques
  rw [Finset.mem_filter, Finset.mem_powersetCard]

private def orth2PairsList (a : V8) : List V8 → ℕ
  | [] => 0
  | b :: l =>
    (if orthV8 a b then (l.filter (fun c => orthV8 a c && orthV8 b c)).length else 0) +
    orth2PairsList a l

def countOrth3List : List V8 → ℕ
  | [] => 0
  | a :: l => orth2PairsList a l + countOrth3List l

def countOrth4List : List V8 → ℕ
  | [] => 0
  | a :: l => countOrth3List (l.filter (fun b => orthV8 a b)) + countOrth4List l

private lemma r0_orth3_count :
    countOrth3List (pos120V8.filter (fun u => orthV8 r0V8 u)) = 4095 := by
  decide +kernel

private def pairsOfList : List V8 → List (Finset V8)
  | [] => []
  | a :: l => (l.filter (orthV8 a)).map (fun b => ({a, b} : Finset V8)) ++ pairsOfList l

private def orth2Plain : List V8 → ℕ
  | [] => 0
  | a :: l => (l.filter (orthV8 a)).length + orth2Plain l

private lemma orth2PairsList_eq_orth2Plain (a : V8) (l : List V8) :
    orth2PairsList a l = orth2Plain (l.filter (orthV8 a)) := by
  induction l with
  | nil => simp [orth2PairsList, orth2Plain]
  | cons b bs ih =>
    dsimp [orth2PairsList, List.filter]
    cases h : orthV8 a b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih
    · simp only [↓reduceIte, orth2Plain]
      congr 1
      rw [List.filter_filter]
      exact congrArg (fun p => (bs.filter p).length) (funext fun c => Bool.and_comm _ _)

private lemma pairsOfList_spec (l : List V8) (hl : l.Nodup) :
    (pairsOfList l).length = orth2Plain l ∧
    (pairsOfList l).Nodup ∧
    (∀ p ∈ pairsOfList l, p ∈ orthCliques 2 l.toFinset) ∧
    (∀ p ∈ orthCliques 2 l.toFinset, p ∈ pairsOfList l) := by
  induction l with
  | nil => simp [pairsOfList, orth2Plain, mem_orthCliques]
  | cons a bs ih =>
    have ha_bs : a ∉ bs := (List.nodup_cons.mp hl).1
    have hbs_nd : bs.Nodup := (List.nodup_cons.mp hl).2
    obtain ⟨ih_len, ih_nd, ih_to, ih_from⟩ := ih hbs_nd
    have hmap_nd : ((bs.filter (orthV8 a)).map (fun b => ({a, b} : Finset V8))).Nodup := by
      refine List.Nodup.map_on ?_ (hbs_nd.filter _)
      intro b1 hb1 b2 hb2 heq
      have h2 := List.mem_filter.mp hb2
      have hb2_mem : b2 ∈ ({a, b1} : Finset V8) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb2_mem
      rcases hb2_mem with hba | rfl
      · exact False.elim (ha_bs (hba ▸ h2.1))
      · rfl
    have hdisj : List.Disjoint ((bs.filter (orthV8 a)).map (fun b => ({a, b} : Finset V8))) (pairsOfList bs) := by
      intro p hp1 hp2
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp1
      have h2 := ih_to {a, b} hp2
      rw [mem_orthCliques] at h2
      exact ha_bs (List.mem_toFinset.mp (h2.1.1 (by simp)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pairsOfList, List.length_append, List.length_map, orth2Plain, ih_len]
    · exact List.nodup_append.mpr ⟨hmap_nd, ih_nd, fun x hx y hy heq => hdisj hx (heq ▸ hy)⟩
    · intro p hp
      dsimp [pairsOfList] at hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp1
        have hbf := List.mem_filter.mp hb
        have hne : a ≠ b := fun h => ha_bs (h ▸ hbf.1)
        rw [mem_orthCliques]
        refine ⟨⟨?_, Finset.card_pair hne⟩, fun x hx y hy hxy => ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [hbf.1]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact False.elim (hxy rfl)
          · exact hbf.2
          · rw [orthV8_symm]; exact hbf.2
          · exact False.elim (hxy rfl)
      · have h2 := ih_to p hp2
        rw [mem_orthCliques] at h2 ⊢
        exact ⟨⟨h2.1.1.trans (fun z hz => List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hz))), h2.1.2⟩, h2.2⟩
    · intro p hp
      rw [mem_orthCliques] at hp
      obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hp.1.2
      have hsub := hp.1.1
      have hbc_orth : orthV8 b c = true := hp.2 b (by simp) c (by simp) hbc
      have hb_mem : b ∈ a :: bs := List.mem_toFinset.mp (hsub (by simp))
      have hc_mem : c ∈ a :: bs := List.mem_toFinset.mp (hsub (by simp))
      dsimp [pairsOfList]
      rw [List.mem_append]
      rcases List.mem_cons.mp hb_mem with rfl | hb_bs
      · left; rw [List.mem_map]
        have hc_bs : c ∈ bs := (List.mem_cons.mp hc_mem).resolve_left hbc.symm
        exact ⟨c, List.mem_filter.mpr ⟨hc_bs, hbc_orth⟩, rfl⟩
      · rcases List.mem_cons.mp hc_mem with rfl | hc_bs
        · left; rw [List.mem_map]
          refine ⟨b, List.mem_filter.mpr ⟨hb_bs, by rw [orthV8_symm]; exact hbc_orth⟩, Finset.pair_comm c b⟩
        · right; apply ih_from
          rw [mem_orthCliques]
          refine ⟨⟨?_, Finset.card_pair hbc⟩, hp.2⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [hb_bs, hc_bs]

private def triplesOfList : List V8 → List (Finset V8)
  | [] => []
  | a :: bs => (pairsOfList (bs.filter (orthV8 a))).map (insert a) ++ triplesOfList bs

private lemma triplesOfList_spec (l : List V8) (hl : l.Nodup) :
    (triplesOfList l).length = countOrth3List l ∧
    (triplesOfList l).Nodup ∧
    (triplesOfList l).toFinset = orthCliques 3 l.toFinset := by
  induction l with
  | nil =>
    refine ⟨rfl, List.nodup_nil, ?_⟩
    ext s
    rw [show triplesOfList [] = [] from rfl, List.toFinset_nil, mem_orthCliques]
    simp only [Finset.notMem_empty, Finset.subset_empty, false_iff, not_and]
    rintro ⟨hsub, hc⟩ _
    rw [Finset.subset_empty.mp hsub] at hc; simp at hc
  | cons a bs ih =>
    have ha_bs : a ∉ bs := (List.nodup_cons.mp hl).1
    have hbs_nd : bs.Nodup := (List.nodup_cons.mp hl).2
    obtain ⟨ih_len, ih_nd, ih_set⟩ := ih hbs_nd
    obtain ⟨p_len, p_nd, p_to, p_from⟩ := pairsOfList_spec (bs.filter (orthV8 a)) (hbs_nd.filter _)
    have hmap_nd : ((pairsOfList (bs.filter (orthV8 a))).map (insert a)).Nodup := by
      refine List.Nodup.map_on ?_ p_nd
      intro s1 hs1 s2 hs2 heq
      have h1 := p_to s1 hs1; have h2 := p_to s2 hs2
      rw [mem_orthCliques] at h1 h2
      have ha1 : a ∉ s1 := fun ha => ha_bs (List.mem_filter.mp (List.mem_toFinset.mp (h1.1.1 ha))).1
      have ha2 : a ∉ s2 := fun ha => ha_bs (List.mem_filter.mp (List.mem_toFinset.mp (h2.1.1 ha))).1
      have : (insert a s1).erase a = (insert a s2).erase a := congrArg (·.erase a) heq
      rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
    have hdisj : List.Disjoint ((pairsOfList (bs.filter (orthV8 a))).map (insert a)) (triplesOfList bs) := by
      intro t ht1 ht2
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht1
      have h2 : insert a s ∈ (triplesOfList bs).toFinset := List.mem_toFinset.mpr ht2
      rw [ih_set, mem_orthCliques] at h2
      exact ha_bs (List.mem_toFinset.mp (h2.1.1 (Finset.mem_insert_self a s)))
    refine ⟨?_, ?_, ?_⟩
    · simp only [triplesOfList, List.length_append, List.length_map, countOrth3List,
        orth2PairsList_eq_orth2Plain, p_len, ih_len]
    · exact List.nodup_append.mpr ⟨hmap_nd, ih_nd, fun x hx y hy heq => hdisj hx (heq ▸ hy)⟩
    · ext t
      dsimp [triplesOfList]
      rw [List.mem_toFinset, List.mem_append, mem_orthCliques]
      constructor
      · rintro (ht1 | ht2)
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht1
          have hs' := p_to s hs
          rw [mem_orthCliques] at hs'
          have ha_s : a ∉ s := fun ha => ha_bs (List.mem_filter.mp (List.mem_toFinset.mp (hs'.1.1 ha))).1
          refine ⟨⟨?_, by rw [Finset.card_insert_of_notMem ha_s, hs'.1.2]⟩, ?_⟩
          · intro z hz; rw [Finset.mem_insert] at hz
            rcases hz with rfl | hz
            · simp
            · simp only [List.mem_toFinset, List.mem_cons]
              exact Or.inr (List.mem_filter.mp (List.mem_toFinset.mp (hs'.1.1 hz))).1
          · intro x hx y hy hxy
            rw [Finset.mem_insert] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact False.elim (hxy rfl)
            · exact (List.mem_filter.mp (List.mem_toFinset.mp (hs'.1.1 hy))).2
            · rw [orthV8_symm]; exact (List.mem_filter.mp (List.mem_toFinset.mp (hs'.1.1 hx))).2
            · exact hs'.2 x hx y hy hxy
        · have ht2' : t ∈ (triplesOfList bs).toFinset := List.mem_toFinset.mpr ht2
          rw [ih_set, mem_orthCliques] at ht2'
          exact ⟨⟨ht2'.1.1.trans (fun z hz => List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hz))), ht2'.1.2⟩, ht2'.2⟩
      · rintro ⟨⟨ht_sub, ht_card⟩, ht_orth⟩
        by_cases ha_t : a ∈ t
        · left
          rw [List.mem_map]
          refine ⟨t.erase a, p_from _ ?_, Finset.insert_erase ha_t⟩
          rw [mem_orthCliques]
          refine ⟨⟨?_, by rw [Finset.card_erase_of_mem ha_t, ht_card]⟩, ?_⟩
          · intro x hx
            have hx_t : x ∈ t := (Finset.erase_subset a t) hx
            have hx_ne : x ≠ a := Finset.ne_of_mem_erase hx
            rw [List.mem_toFinset, List.mem_filter]
            exact ⟨(List.mem_cons.mp (List.mem_toFinset.mp (ht_sub hx_t))).resolve_left hx_ne,
              ht_orth a ha_t x hx_t hx_ne.symm⟩
          · intro x hx y hy hxy
            exact ht_orth x (Finset.erase_subset a t hx) y (Finset.erase_subset a t hy) hxy
        · right
          rw [← List.mem_toFinset, ih_set, mem_orthCliques]
          refine ⟨⟨?_, ht_card⟩, ht_orth⟩
          intro x hx
          have hx_ne : x ≠ a := fun h => ha_t (h ▸ hx)
          exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (ht_sub hx))).resolve_left hx_ne)

private lemma countOrth3List_eq (l : List V8) (hl : l.Nodup) :
    countOrth3List l = (orthCliques 3 l.toFinset).card := by
  obtain ⟨h1, h2, h3⟩ := triplesOfList_spec l hl
  rw [← h1, ← h3, List.toFinset_card_of_nodup h2]

private def quadsOfList : List V8 → List (Finset V8)
  | [] => []
  | a :: bs => (triplesOfList (bs.filter (orthV8 a))).map (insert a) ++ quadsOfList bs

private lemma quadsOfList_spec (l : List V8) (hl : l.Nodup) :
    (quadsOfList l).length = countOrth4List l ∧
    (quadsOfList l).Nodup ∧
    (quadsOfList l).toFinset = orthCliques 4 l.toFinset := by
  induction l with
  | nil =>
    refine ⟨rfl, List.nodup_nil, ?_⟩
    ext q
    rw [show quadsOfList [] = [] from rfl, List.toFinset_nil, mem_orthCliques]
    simp only [Finset.notMem_empty, Finset.subset_empty, false_iff, not_and]
    rintro ⟨hsub, hc⟩ _
    rw [Finset.subset_empty.mp hsub] at hc; simp at hc
  | cons a bs ih =>
    have ha_bs : a ∉ bs := (List.nodup_cons.mp hl).1
    have hbs_nd : bs.Nodup := (List.nodup_cons.mp hl).2
    obtain ⟨ih_len, ih_nd, ih_set⟩ := ih hbs_nd
    obtain ⟨t_len, t_nd, t_set⟩ := triplesOfList_spec (bs.filter (orthV8 a)) (hbs_nd.filter _)
    have hmap_nd : ((triplesOfList (bs.filter (orthV8 a))).map (insert a)).Nodup := by
      refine List.Nodup.map_on ?_ t_nd
      intro s1 hs1 s2 hs2 heq
      have h1 : s1 ∈ orthCliques 3 (bs.filter (orthV8 a)).toFinset := by
        rw [← t_set, List.mem_toFinset]; exact hs1
      have h2 : s2 ∈ orthCliques 3 (bs.filter (orthV8 a)).toFinset := by
        rw [← t_set, List.mem_toFinset]; exact hs2
      rw [mem_orthCliques] at h1 h2
      have ha1 : a ∉ s1 := fun ha => ha_bs (List.mem_filter.mp (List.mem_toFinset.mp (h1.1.1 ha))).1
      have ha2 : a ∉ s2 := fun ha => ha_bs (List.mem_filter.mp (List.mem_toFinset.mp (h2.1.1 ha))).1
      have : (insert a s1).erase a = (insert a s2).erase a := congrArg (·.erase a) heq
      rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
    have hdisj : List.Disjoint ((triplesOfList (bs.filter (orthV8 a))).map (insert a)) (quadsOfList bs) := by
      intro q hq1 hq2
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hq1
      have h2 : insert a s ∈ (quadsOfList bs).toFinset := List.mem_toFinset.mpr hq2
      rw [ih_set, mem_orthCliques] at h2
      exact ha_bs (List.mem_toFinset.mp (h2.1.1 (Finset.mem_insert_self a s)))
    refine ⟨?_, ?_, ?_⟩
    · simp only [quadsOfList, List.length_append, List.length_map, countOrth4List, t_len, ih_len]
    · exact List.nodup_append.mpr ⟨hmap_nd, ih_nd, fun x hx y hy heq => hdisj hx (heq ▸ hy)⟩
    · ext q
      dsimp [quadsOfList]
      rw [List.mem_toFinset, List.mem_append, mem_orthCliques]
      constructor
      · rintro (hq1 | hq2)
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq1
          have hs' : s ∈ orthCliques 3 (bs.filter (orthV8 a)).toFinset := by
            rw [← t_set, List.mem_toFinset]; exact hs
          rw [mem_orthCliques] at hs'
          have ha_s : a ∉ s := fun ha => ha_bs (List.mem_filter.mp (List.mem_toFinset.mp (hs'.1.1 ha))).1
          refine ⟨⟨?_, by rw [Finset.card_insert_of_notMem ha_s, hs'.1.2]⟩, ?_⟩
          · intro z hz; rw [Finset.mem_insert] at hz
            rcases hz with rfl | hz
            · simp
            · simp only [List.mem_toFinset, List.mem_cons]
              exact Or.inr (List.mem_filter.mp (List.mem_toFinset.mp (hs'.1.1 hz))).1
          · intro x hx y hy hxy
            rw [Finset.mem_insert] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact False.elim (hxy rfl)
            · exact (List.mem_filter.mp (List.mem_toFinset.mp (hs'.1.1 hy))).2
            · rw [orthV8_symm]; exact (List.mem_filter.mp (List.mem_toFinset.mp (hs'.1.1 hx))).2
            · exact hs'.2 x hx y hy hxy
        · have hq2' : q ∈ (quadsOfList bs).toFinset := List.mem_toFinset.mpr hq2
          rw [ih_set, mem_orthCliques] at hq2'
          exact ⟨⟨hq2'.1.1.trans (fun z hz => List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hz))), hq2'.1.2⟩, hq2'.2⟩
      · rintro ⟨⟨hq_sub, hq_card⟩, hq_orth⟩
        by_cases ha_q : a ∈ q
        · left
          rw [List.mem_map]
          have hs_in : q.erase a ∈ orthCliques 3 (bs.filter (orthV8 a)).toFinset := by
            rw [mem_orthCliques]
            refine ⟨⟨?_, by rw [Finset.card_erase_of_mem ha_q, hq_card]⟩, ?_⟩
            · intro x hx
              have hx_q := (Finset.erase_subset a q) hx
              have hx_ne := Finset.ne_of_mem_erase hx
              rw [List.mem_toFinset, List.mem_filter]
              exact ⟨(List.mem_cons.mp (List.mem_toFinset.mp (hq_sub hx_q))).resolve_left hx_ne,
                hq_orth a ha_q x hx_q hx_ne.symm⟩
            · intro x hx y hy hxy
              exact hq_orth x (Finset.erase_subset a q hx) y (Finset.erase_subset a q hy) hxy
          rw [← t_set, List.mem_toFinset] at hs_in
          exact ⟨q.erase a, hs_in, Finset.insert_erase ha_q⟩
        · right
          rw [← List.mem_toFinset, ih_set, mem_orthCliques]
          refine ⟨⟨?_, hq_card⟩, hq_orth⟩
          intro x hx
          have hx_ne : x ≠ a := fun h => ha_q (h ▸ hx)
          exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hq_sub hx))).resolve_left hx_ne)

lemma countOrth4List_eq (l : List V8) (hl : l.Nodup) :
    countOrth4List l = (orthCliques 4 l.toFinset).card := by
  obtain ⟨h1, h2, h3⟩ := quadsOfList_spec l hl
  rw [← h1, ← h3, List.toFinset_card_of_nodup h2]

/-! ### Part 3: `W(E_8)` transitivity on `pos120V8` and double counting `4 * N = 120 * 4095` -/

private def reflStepV8 (k : Fin 8) (u : V8) : V8 :=
  if k.1 = 0 then ⟨-u.x0 + u.x2, u.x1, u.x2, u.x3, u.x4, u.x5, u.x6, u.x7⟩
  else if k.1 = 1 then ⟨u.x0, -u.x1 + u.x3, u.x2, u.x3, u.x4, u.x5, u.x6, u.x7⟩
  else if k.1 = 2 then ⟨u.x0, u.x1, u.x0 - u.x2 + u.x3, u.x3, u.x4, u.x5, u.x6, u.x7⟩
  else if k.1 = 3 then ⟨u.x0, u.x1, u.x2, u.x1 + u.x2 - u.x3 + u.x4, u.x4, u.x5, u.x6, u.x7⟩
  else if k.1 = 4 then ⟨u.x0, u.x1, u.x2, u.x3, u.x3 - u.x4 + u.x5, u.x5, u.x6, u.x7⟩
  else if k.1 = 5 then ⟨u.x0, u.x1, u.x2, u.x3, u.x4, u.x4 - u.x5 + u.x6, u.x6, u.x7⟩
  else if k.1 = 6 then ⟨u.x0, u.x1, u.x2, u.x3, u.x4, u.x5, u.x5 - u.x6 + u.x7, u.x7⟩
  else ⟨u.x0, u.x1, u.x2, u.x3, u.x4, u.x5, u.x6, u.x6 - u.x7⟩

private lemma V8_ext {u v : V8}
    (h0 : u.x0 = v.x0) (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) (h3 : u.x3 = v.x3)
    (h4 : u.x4 = v.x4) (h5 : u.x5 = v.x5) (h6 : u.x6 = v.x6) (h7 : u.x7 = v.x7) : u = v := by
  cases u; cases v; simp only [V8.mk.injEq]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private lemma reflStepV8_orth (k : Fin 8) (u v : V8) :
    dotV8 (reflStepV8 k u) (mulE8V8 (reflStepV8 k v)) = dotV8 u (mulE8V8 v) := by
  fin_cases k <;> simp [reflStepV8, dotV8, mulE8V8] <;> ring

private lemma reflStepV8_invol (k : Fin 8) (u : V8) :
    reflStepV8 k (reflStepV8 k u) = u := by
  fin_cases k <;> (cases u; apply V8_ext <;> simp [reflStepV8] <;> ring)

private lemma reflStepV8_neg (k : Fin 8) (u : V8) :
    reflStepV8 k (negV8 u) = negV8 (reflStepV8 k u) := by
  fin_cases k <;> (cases u; apply V8_ext <;> simp [reflStepV8, negV8] <;> ring)

private def evalWordV8 (w : List (Fin 8)) (u : V8) : V8 :=
  w.foldr reflStepV8 u

private lemma evalWordV8_orth (w : List (Fin 8)) (u v : V8) :
    orthV8 (evalWordV8 w u) (evalWordV8 w v) = orthV8 u v := by
  unfold orthV8
  induction w with
  | nil => rfl
  | cons k ks ih => dsimp [evalWordV8]; rw [reflStepV8_orth]; exact ih

private lemma evalWordV8_neg (w : List (Fin 8)) (u : V8) :
    evalWordV8 w (negV8 u) = negV8 (evalWordV8 w u) := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    change reflStepV8 k (evalWordV8 ks (negV8 u)) = negV8 (reflStepV8 k (evalWordV8 ks u))
    rw [ih, reflStepV8_neg]

private lemma evalWordV8_inv (w : List (Fin 8)) (u : V8) :
    evalWordV8 w.reverse (evalWordV8 w u) = u := by
  induction w generalizing u with
  | nil => rfl
  | cons k ks ih =>
    dsimp [evalWordV8]
    rw [List.reverse_cons]
    change ((ks.reverse ++ [k]).foldr reflStepV8 (reflStepV8 k (ks.foldr reflStepV8 u))) = u
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, reflStepV8_invol]
    exact ih u

private lemma orthV8_neg_left (u v : V8) : orthV8 (negV8 u) v = orthV8 u v := by
  have hd : dotV8 (negV8 u) (mulE8V8 v) = - dotV8 u (mulE8V8 v) := by
    unfold negV8 dotV8; ring
  unfold orthV8
  rw [hd]
  by_cases h : dotV8 u (mulE8V8 v) = 0 <;> simp [h]

private lemma orthV8_neg_right (u v : V8) : orthV8 u (negV8 v) = orthV8 u v := by
  have hm : mulE8V8 (negV8 v) = negV8 (mulE8V8 v) := by
    cases v; simp only [mulE8V8, negV8, V8.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring
  have hd : dotV8 u (mulE8V8 (negV8 v)) = - dotV8 u (mulE8V8 v) := by
    rw [hm]; unfold negV8 dotV8; ring
  unfold orthV8
  rw [hd]
  by_cases h : dotV8 u (mulE8V8 v) = 0 <;> simp [h]

private lemma evalWordV8_preserves_rl (w : List (Fin 8)) (u : V8) (hu : u ∈ rlV8_p6) :
    evalWordV8 w u ∈ rlV8_p6 := by
  have hnorm : dotV8 (evalWordV8 w u) (mulE8V8 (evalWordV8 w u)) = 2 := by
    have h1 : ∀ a b, dotV8 (evalWordV8 w a) (mulE8V8 (evalWordV8 w b)) = dotV8 a (mulE8V8 b) := by
      intro a b
      induction w with
      | nil => rfl
      | cons k ks ih => dsimp [evalWordV8]; rw [reflStepV8_orth]; exact ih
    rw [h1]
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    rw [mulE8V8_eq, dotV8_toV8_p6]
    exact (rl_iff_pair_two r).mp hr
  have hr : ofV8 (evalWordV8 w u) ∈ rl := by
    rw [rl_iff_pair_two]
    unfold pair
    rw [← dotV8_toV8_p6, ← mulE8V8_eq, toV8_ofV8_p6]
    exact hnorm
  exact List.mem_map.mpr ⟨_, hr, toV8_ofV8_p6 _⟩

private def canonV8 (u : V8) : V8 :=
  if u ∈ pos120V8 then u else negV8 u

private lemma canonV8_mem (u : V8) (hu : u ∈ rlV8_p6) : canonV8 u ∈ pos120V8 := by
  dsimp [canonV8]
  split_ifs with h
  · exact h
  · exact (pos120_spec.2.2.2 u hu).resolve_left h

private lemma canonV8_orth (u v : V8) : orthV8 (canonV8 u) (canonV8 v) = orthV8 u v := by
  dsimp [canonV8]
  split_ifs <;> simp [orthV8_neg_left, orthV8_neg_right]

private def words120 : List (List (Fin 8)) :=
  [[],
  [7, 6],
  [6],
  [6, 7, 5, 6],
  [7, 5, 6],
  [5, 6],
  [5, 6, 7, 4, 5, 6],
  [6, 7, 4, 5, 6],
  [7, 4, 5, 6],
  [4, 5, 6],
  [4, 5, 6, 7, 3, 4, 5, 6],
  [5, 6, 7, 3, 4, 5, 6],
  [6, 7, 3, 4, 5, 6],
  [7, 3, 4, 5, 6],
  [3, 4, 5, 6],
  [3, 4, 5, 6, 7, 2, 3, 4, 5, 6],
  [4, 5, 6, 7, 2, 3, 4, 5, 6],
  [5, 6, 7, 2, 3, 4, 5, 6],
  [6, 7, 2, 3, 4, 5, 6],
  [7, 2, 3, 4, 5, 6],
  [2, 3, 4, 5, 6],
  [3, 4, 5, 6, 7, 1, 3, 4, 5, 6],
  [4, 5, 6, 7, 1, 3, 4, 5, 6],
  [5, 6, 7, 1, 3, 4, 5, 6],
  [6, 7, 1, 3, 4, 5, 6],
  [7, 1, 3, 4, 5, 6],
  [1, 3, 4, 5, 6],
  [4, 5, 6, 7, 2, 1, 3, 4, 5, 6],
  [5, 6, 7, 2, 1, 3, 4, 5, 6],
  [6, 7, 2, 1, 3, 4, 5, 6],
  [7, 2, 1, 3, 4, 5, 6],
  [2, 1, 3, 4, 5, 6],
  [5, 6, 7, 3, 2, 1, 3, 4, 5, 6],
  [6, 7, 3, 2, 1, 3, 4, 5, 6],
  [7, 3, 2, 1, 3, 4, 5, 6],
  [3, 2, 1, 3, 4, 5, 6],
  [6, 7, 4, 3, 2, 1, 3, 4, 5, 6],
  [7, 4, 3, 2, 1, 3, 4, 5, 6],
  [4, 3, 2, 1, 3, 4, 5, 6],
  [7, 5, 4, 3, 2, 1, 3, 4, 5, 6],
  [5, 4, 3, 2, 1, 3, 4, 5, 6],
  [6, 5, 4, 3, 2, 1, 3, 4, 5, 6],
  [2, 3, 4, 5, 6, 7, 0, 2, 3, 4, 5, 6],
  [3, 4, 5, 6, 7, 0, 2, 3, 4, 5, 6],
  [4, 5, 6, 7, 0, 2, 3, 4, 5, 6],
  [5, 6, 7, 0, 2, 3, 4, 5, 6],
  [6, 7, 0, 2, 3, 4, 5, 6],
  [7, 0, 2, 3, 4, 5, 6],
  [0, 2, 3, 4, 5, 6],
  [4, 5, 6, 7, 0, 2, 1, 3, 4, 5, 6],
  [5, 6, 7, 0, 2, 1, 3, 4, 5, 6],
  [6, 7, 0, 2, 1, 3, 4, 5, 6],
  [7, 0, 2, 1, 3, 4, 5, 6],
  [0, 2, 1, 3, 4, 5, 6],
  [5, 6, 7, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 7, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 3, 0, 2, 1, 3, 4, 5, 6],
  [3, 0, 2, 1, 3, 4, 5, 6],
  [6, 7, 4, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 4, 3, 0, 2, 1, 3, 4, 5, 6],
  [4, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 5, 4, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 4, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 5, 4, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 6, 7, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 7, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 7, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 5, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 5, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 7, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 6, 4, 5, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 7, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 6, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 6, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [4, 5, 6, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [1, 3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [2, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6],
  [7, 6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6]]

private lemma words120_spec :
    (pos120V8.zip words120).all (fun p =>
      let img := evalWordV8 p.2 r0V8
      (img == p.1) || (negV8 img == p.1)) = true := by
  decide +kernel

private lemma words120_len : words120.length = 120 := by decide +kernel

private lemma exists_word_r0 (u : V8) (hu : u ∈ pos120V8) :
    ∃ w : List (Fin 8), canonV8 (evalWordV8 w r0V8) = u := by
  have hlen : pos120V8.length ≤ words120.length := by rw [pos120_spec.1, words120_len]
  have hfst : (pos120V8.zip words120).map Prod.fst = pos120V8 := List.map_fst_zip hlen
  rw [← hfst, List.mem_map] at hu
  obtain ⟨⟨u', w⟩, hmem, rfl⟩ := hu
  have hchk := List.all_eq_true.mp words120_spec (u', w) hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at hchk
  have hu'_mem : u' ∈ pos120V8 := by rw [← hfst]; exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  refine ⟨w, ?_⟩
  rcases hchk with hpos | hneg
  · rw [hpos]; exact if_pos hu'_mem
  · have heq : evalWordV8 w r0V8 = negV8 u' := by
      have hn : negV8 (negV8 (evalWordV8 w r0V8)) = negV8 u' := by rw [hneg]
      cases h1 : evalWordV8 w r0V8; rw [h1] at hn; simp [negV8] at hn ⊢; exact hn
    have hnot : evalWordV8 w r0V8 ∉ pos120V8 := heq ▸ (pos120_spec.2.2.1 u' hu'_mem).2.1
    rw [canonV8, if_neg hnot, ← hneg]

private lemma lineMap_inv (w : List (Fin 8)) (u : V8) (hu : u ∈ pos120V8) :
    canonV8 (evalWordV8 w.reverse (canonV8 (evalWordV8 w u))) = u := by
  have hneg_not : negV8 u ∉ pos120V8 := (pos120_spec.2.2.1 u hu).2.1
  have hnn : negV8 (negV8 u) = u := by cases u; simp [negV8]
  by_cases h1 : evalWordV8 w u ∈ pos120V8
  · rw [show canonV8 (evalWordV8 w u) = evalWordV8 w u from if_pos h1, evalWordV8_inv]
    exact if_pos hu
  · rw [show canonV8 (evalWordV8 w u) = negV8 (evalWordV8 w u) from if_neg h1,
      evalWordV8_neg, evalWordV8_inv]
    exact (if_neg hneg_not).trans hnn

private lemma lineMap_orth (w : List (Fin 8)) (u v : V8) :
    orthV8 (canonV8 (evalWordV8 w u)) (canonV8 (evalWordV8 w v)) = orthV8 u v := by
  rw [canonV8_orth, evalWordV8_orth]

private lemma lineMap_bij (w : List (Fin 8)) :
    (∀ u ∈ pos120V8, canonV8 (evalWordV8 w u) ∈ pos120V8) ∧
    (∀ u1 ∈ pos120V8, ∀ u2 ∈ pos120V8,
      canonV8 (evalWordV8 w u1) = canonV8 (evalWordV8 w u2) → u1 = u2) := by
  refine ⟨fun u hu => canonV8_mem _ (evalWordV8_preserves_rl w u (pos120_spec.2.2.1 u hu).1), ?_⟩
  intro u1 hu1 u2 hu2 heq
  have h := congrArg (fun z => canonV8 (evalWordV8 w.reverse z)) heq
  rwa [lineMap_inv w u1 hu1, lineMap_inv w u2 hu2] at h

private def orthNbrsFinset (u : V8) : Finset V8 :=
  pos120V8.toFinset.filter (fun v => orthV8 u v = true)

private lemma triplesAt_card_eq_r0 (u : V8) (hu : u ∈ pos120V8) :
    (orthCliques 3 (orthNbrsFinset u)).card = 4095 := by
  obtain ⟨w, hw⟩ := exists_word_r0 u hu
  let f : V8 → V8 := fun z => canonV8 (evalWordV8 w z)
  have hbij := lineMap_bij w
  have hf_mem : ∀ z ∈ pos120V8.toFinset, f z ∈ pos120V8.toFinset := fun z hz =>
    List.mem_toFinset.mpr (hbij.1 z (List.mem_toFinset.mp hz))
  have hf_inj : ∀ z1 ∈ pos120V8.toFinset, ∀ z2 ∈ pos120V8.toFinset, f z1 = f z2 → z1 = z2 :=
    fun z1 hz1 z2 hz2 => hbij.2 z1 (List.mem_toFinset.mp hz1) z2 (List.mem_toFinset.mp hz2)
  have hnbr_map : ∀ z ∈ orthNbrsFinset r0V8, f z ∈ orthNbrsFinset u := by
    intro z hz
    simp only [orthNbrsFinset, Finset.mem_filter] at hz ⊢
    refine ⟨hf_mem z hz.1, ?_⟩
    rw [← hw]; dsimp [f]; rw [lineMap_orth]; exact hz.2
  have hF_inj : ∀ s1 ∈ orthCliques 3 (orthNbrsFinset r0V8),
      ∀ s2 ∈ orthCliques 3 (orthNbrsFinset r0V8), s1.image f = s2.image f → s1 = s2 := by
    intro s1 hs1 s2 hs2 himg
    have hsub1 : ∀ x ∈ s1, x ∈ pos120V8.toFinset := fun x hx => by
      rw [mem_orthCliques] at hs1
      exact (Finset.mem_filter.mp (hs1.1.1 hx)).1
    have hsub2 : ∀ x ∈ s2, x ∈ pos120V8.toFinset := fun x hx => by
      rw [mem_orthCliques] at hs2
      exact (Finset.mem_filter.mp (hs2.1.1 hx)).1
    ext x
    constructor
    · intro hx
      have hmem : f x ∈ s2.image f := himg ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      rwa [hf_inj x (hsub1 x hx) y (hsub2 y hy) hyx.symm]
    · intro hx
      have hmem : f x ∈ s1.image f := himg.symm ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      rwa [hf_inj x (hsub2 x hx) y (hsub1 y hy) hyx.symm]
  have hF_mem : ∀ s ∈ orthCliques 3 (orthNbrsFinset r0V8), s.image f ∈ orthCliques 3 (orthNbrsFinset u) := by
    intro s hs
    rw [mem_orthCliques] at hs ⊢
    have hs_sub : ∀ x ∈ s, x ∈ pos120V8.toFinset := fun x hx => (Finset.mem_filter.mp (hs.1.1 hx)).1
    have hcard_img : (s.image f).card = s.card :=
      Finset.card_image_of_injOn (fun x hx y hy => hf_inj x (hs_sub x hx) y (hs_sub y hy))
    refine ⟨⟨?_, by rw [hcard_img, hs.1.2]⟩, ?_⟩
    · intro z hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact hnbr_map x (hs.1.1 hx)
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      dsimp [f]; rw [lineMap_orth]; exact hs.2 x hx y hy hxy
  have hF_surj : ∀ t ∈ orthCliques 3 (orthNbrsFinset u), ∃ s, ∃ (_ : s ∈ orthCliques 3 (orthNbrsFinset r0V8)), s.image f = t := by
    intro t ht
    let g : V8 → V8 := fun z => canonV8 (evalWordV8 w.reverse z)
    have hinv_back : ∀ z ∈ pos120V8.toFinset, f (g z) = z := fun z hz => by
      dsimp [f, g]
      have h := lineMap_inv w.reverse z (List.mem_toFinset.mp hz)
      simpa only [List.reverse_reverse] using h
    have hg_mem : ∀ z ∈ orthNbrsFinset u, g z ∈ orthNbrsFinset r0V8 := by
      intro z hz
      simp only [orthNbrsFinset, Finset.mem_filter] at hz ⊢
      have hzm := List.mem_toFinset.mp hz.1
      refine ⟨List.mem_toFinset.mpr (canonV8_mem _ (evalWordV8_preserves_rl w.reverse z (pos120_spec.2.2.1 z hzm).1)), ?_⟩
      have h1 : f (g z) = z := hinv_back z hz.1
      have h2 : f r0V8 = u := hw
      have ho := hz.2
      rw [← h1, ← h2] at ho
      dsimp [f] at ho; rw [lineMap_orth] at ho; exact ho
    rw [mem_orthCliques] at ht
    refine ⟨t.image g, ⟨?_, ?_⟩⟩
    · rw [mem_orthCliques]
      have ht_sub : ∀ z ∈ t, z ∈ pos120V8.toFinset := fun z hz => (Finset.mem_filter.mp (ht.1.1 hz)).1
      have hg_inj : ∀ z1 ∈ t, ∀ z2 ∈ t, g z1 = g z2 → z1 = z2 := fun z1 hz1 z2 hz2 h => by
        have := congrArg f h
        rwa [hinv_back z1 (ht_sub z1 hz1), hinv_back z2 (ht_sub z2 hz2)] at this
      refine ⟨⟨?_, by rw [Finset.card_image_of_injOn hg_inj, ht.1.2]⟩, ?_⟩
      · intro a ha; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha; exact hg_mem z (ht.1.1 hz)
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        have hxy : x ≠ y := fun h => hab (by rw [h])
        dsimp [g]; rw [lineMap_orth]; exact ht.2 x hx y hy hxy
    · ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
        rwa [hinv_back y (Finset.mem_filter.mp (ht.1.1 hy)).1]
      · intro hz
        refine ⟨g z, Finset.mem_image_of_mem g hz, hinv_back z (Finset.mem_filter.mp (ht.1.1 hz)).1⟩
  have hcard_eq : (orthCliques 3 (orthNbrsFinset u)).card = (orthCliques 3 (orthNbrsFinset r0V8)).card :=
    (Finset.card_bij (fun s _ => s.image f) hF_mem hF_inj hF_surj).symm
  rw [hcard_eq]
  have hnd : (pos120V8.filter (fun v => orthV8 r0V8 v)).Nodup := pos120_spec.2.1.filter _
  have hfin : (pos120V8.filter (fun v => orthV8 r0V8 v)).toFinset = orthNbrsFinset r0V8 := by
    ext x; simp [orthNbrsFinset, List.mem_toFinset, List.mem_filter]
  rw [← hfin, ← countOrth3List_eq _ hnd, r0_orth3_count]

/-- Double counting: `4 * (orthCliques 4 pos120V8.toFinset).card = 120 * 4095`. -/
lemma orth4_lines_card : (orthCliques 4 pos120V8.toFinset).card = 122850 := by
  let Q := orthCliques 4 pos120V8.toFinset
  let inc : Finset (V8 × Finset V8) := (pos120V8.toFinset ×ˢ Q).filter fun p => p.1 ∈ p.2
  have hQ : inc.card = ∑ q ∈ Q, (pos120V8.toFinset.filter (fun u => u ∈ q)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [Finset.card_filter]
  have hQ4 : inc.card = 4 * Q.card := by
    rw [hQ]
    have h4 : ∀ q ∈ Q, (pos120V8.toFinset.filter (fun u => u ∈ q)).card = 4 := by
      intro q hq
      dsimp [Q] at hq
      rw [mem_orthCliques] at hq
      have heq : pos120V8.toFinset.filter (fun u => u ∈ q) = q := by
        ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hq.1.1 h
      rw [heq, hq.1.2]
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  have hU : inc.card = ∑ u ∈ pos120V8.toFinset, (Q.filter (fun q => u ∈ q)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Finset.card_filter]
  have hU4095 : inc.card = 120 * 4095 := by
    rw [hU]
    have hfib : ∀ u ∈ pos120V8.toFinset, (Q.filter (fun q => u ∈ q)).card = 4095 := by
      intro u hu
      rw [← triplesAt_card_eq_r0 u (List.mem_toFinset.mp hu)]
      refine (Finset.card_bij (fun t _ => insert u t) ?_ ?_ ?_).symm
      · intro t ht
        rw [mem_orthCliques] at ht
        have hu_not : u ∉ t := by
          intro hmu
          have ho : orthV8 u u = true := (Finset.mem_filter.mp (ht.1.1 hmu)).2
          have hno := (pos120_spec.2.2.1 u (List.mem_toFinset.mp hu)).2.2
          simp [hno] at ho
        rw [Finset.mem_filter]
        change insert u t ∈ orthCliques 4 pos120V8.toFinset ∧ u ∈ insert u t
        rw [mem_orthCliques]
        refine ⟨⟨⟨?_, by rw [Finset.card_insert_of_notMem hu_not, ht.1.2]⟩, ?_⟩, Finset.mem_insert_self u t⟩
        · intro z hz; rw [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact hu
          · exact (Finset.mem_filter.mp (ht.1.1 hz)).1
        · intro a ha b hb hab
          rw [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact False.elim (hab rfl)
          · exact (Finset.mem_filter.mp (ht.1.1 hb)).2
          · rw [orthV8_symm]; exact (Finset.mem_filter.mp (ht.1.1 ha)).2
          · exact ht.2 a ha b hb hab
      · intro t1 ht1 t2 ht2 heq
        rw [mem_orthCliques] at ht1 ht2
        have hu1 : u ∉ t1 := fun h => by
          have := (Finset.mem_filter.mp (ht1.1.1 h)).2
          have hno := (pos120_spec.2.2.1 u (List.mem_toFinset.mp hu)).2.2; simp_all
        have hu2 : u ∉ t2 := fun h => by
          have := (Finset.mem_filter.mp (ht2.1.1 h)).2
          have hno := (pos120_spec.2.2.1 u (List.mem_toFinset.mp hu)).2.2; simp_all
        have he := congrArg (·.erase u) heq
        rwa [Finset.erase_insert hu1, Finset.erase_insert hu2] at he
      · intro q hq
        rw [Finset.mem_filter] at hq
        have hq0 : q ∈ orthCliques 4 pos120V8.toFinset := hq.1
        rw [mem_orthCliques] at hq0
        refine ⟨q.erase u, ⟨?_, Finset.insert_erase hq.2⟩⟩
        rw [mem_orthCliques]
        refine ⟨⟨?_, by rw [Finset.card_erase_of_mem hq.2, hq0.1.2]⟩, ?_⟩
        · intro x hx
          have hxq := (Finset.erase_subset u q) hx
          have hne := Finset.ne_of_mem_erase hx
          exact Finset.mem_filter.mpr ⟨hq0.1.1 hxq, hq0.2 u hq.2 x hxq hne.symm⟩
        · intro a ha b hb hab
          exact hq0.2 a (Finset.erase_subset u q ha) b (Finset.erase_subset u q hb) hab
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, List.toFinset_card_of_nodup pos120_spec.2.1,
      pos120_spec.1, smul_eq_mul]
  have hcard_eq : 4 * (orthCliques 4 pos120V8.toFinset).card = 120 * 4095 := hQ4.symm.trans hU4095
  omega

/-- Signed root `4`-tuples: `(orthCliques 4 rlV8_p6.toFinset).card = 16 * 122850 = 1,965,600`. -/
lemma orth4_roots_card : (orthCliques 4 rlV8_p6.toFinset).card = 1965600 := by
  let R4 := orthCliques 4 rlV8_p6.toFinset
  let L4 := orthCliques 4 pos120V8.toFinset
  have hfib : R4.card = ∑ s ∈ L4, (R4.filter (fun t => t.image canonV8 = s)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t ht => by
      dsimp [R4] at ht
      rw [Finset.mem_coe, mem_orthCliques] at ht
      change t.image canonV8 ∈ orthCliques 4 pos120V8.toFinset
      rw [mem_orthCliques]
      have hinj : ∀ a ∈ t, ∀ b ∈ t, canonV8 a = canonV8 b → a = b := by
        intro a ha b hb heq
        by_contra hab
        have ho := ht.2 a ha b hb hab
        have hac := canonV8_orth a b
        have hb_c := canonV8_mem b (List.mem_toFinset.mp (ht.1.1 hb))
        have hno := (pos120_spec.2.2.1 _ hb_c).2.2
        rw [← hac, heq] at ho
        simp [hno] at ho
      refine ⟨⟨?_, by rw [Finset.card_image_of_injOn hinj, ht.1.2]⟩, ?_⟩
      · intro z hz; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact List.mem_toFinset.mpr (canonV8_mem a (List.mem_toFinset.mp (ht.1.1 ha)))
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        have hab : a ≠ b := fun h => hxy (by rw [h])
        rw [canonV8_orth]; exact ht.2 a ha b hb hab)
  have h16 : ∀ s ∈ L4, (R4.filter (fun t => t.image canonV8 = s)).card = 16 := by
    intro s hs
    dsimp [L4] at hs
    rw [mem_orthCliques] at hs
    have hcard_f : Fintype.card (s → Bool) = 16 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hs.1.2]; norm_num
    rw [← hcard_f]
    symm
    refine Finset.card_bij (fun (f : s → Bool) _ =>
        s.attach.image (fun x => if f x then x.1 else negV8 x.1)) ?_ ?_ ?_
    · intro f _
      have hm : ∀ x ∈ s, x ∈ pos120V8 ∧ negV8 x ∉ pos120V8 ∧ negV8 x ∈ rlV8_p6 := fun x hx => by
        have hx' := List.mem_toFinset.mp (hs.1.1 hx)
        have hsp := pos120_spec.2.2.1 x hx'
        have hr_neg : negV8 x ∈ rlV8_p6 := by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hsp.1
          rw [negV8_eq]
          refine List.mem_map.mpr ⟨-r, ?_, rfl⟩
          rw [rl_iff_pair_two]
          have hr2 := (rl_iff_pair_two r).mp hr
          unfold pair; rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]; exact hr2
        exact ⟨hx', hsp.2.1, hr_neg⟩
      have hcan : ∀ (x : s), canonV8 (if f x then x.1 else negV8 x.1) = x.1 := fun x => by
        have hxm := hm x.1 x.2
        split_ifs
        · exact if_pos hxm.1
        · rw [canonV8, if_neg hxm.2.1]; cases x.1; simp [negV8]
      have hinj_s : ∀ x1 ∈ s.attach, ∀ x2 ∈ s.attach,
          (if f x1 then x1.1 else negV8 x1.1) = (if f x2 then x2.1 else negV8 x2.1) → x1 = x2 := by
        intro x1 _ x2 _ heq
        have hc := congrArg canonV8 heq
        rw [hcan x1, hcan x2] at hc
        exact Subtype.ext hc
      rw [Finset.mem_filter]
      change s.attach.image (fun x => if f x then x.1 else negV8 x.1) ∈ orthCliques 4 rlV8_p6.toFinset ∧
        (s.attach.image (fun x => if f x then x.1 else negV8 x.1)).image canonV8 = s
      rw [mem_orthCliques]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        have hxm := hm x.1 x.2
        split_ifs
        · exact List.mem_toFinset.mpr (pos120_spec.2.2.1 x.1 hxm.1).1
        · exact List.mem_toFinset.mpr hxm.2.2
      · rw [Finset.card_image_of_injOn hinj_s, Finset.card_attach, hs.1.2]
      · intro a ha b hb hab
        obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hb
        have hx12 : x1.1 ≠ x2.1 := fun h => hab (by rw [Subtype.ext h])
        rw [← canonV8_orth, hcan x1, hcan x2]
        exact hs.2 x1.1 x1.2 x2.1 x2.2 hx12
      · ext z
        rw [Finset.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
          rw [hcan x]; exact x.2
        · intro hz
          exact ⟨if f ⟨z, hz⟩ then z else negV8 z,
            Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨z, hz⟩), hcan ⟨z, hz⟩⟩
    · intro f1 _ f2 _ heq
      funext ⟨x, hx⟩
      have hx_pos : x ∈ pos120V8 := List.mem_toFinset.mp (hs.1.1 hx)
      have hxm := pos120_spec.2.2.1 x hx_pos
      have hxne : x ≠ negV8 x := fun h => hxm.2.1 (h ▸ hx_pos)
      have hcan : ∀ (g : s → Bool), canonV8 (if g ⟨x, hx⟩ then x else negV8 x) = x := fun g => by
        split_ifs
        · exact if_pos hx_pos
        · rw [canonV8, if_neg hxm.2.1]; cases x; simp [negV8]
      have hmem1 : (if f1 ⟨x, hx⟩ then x else negV8 x) ∈
          s.attach.image (fun y => if f2 y then y.1 else negV8 y.1) := by
        rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨x, hx⟩)
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem1
      have hcy := congrArg canonV8 hy
      have hy_can : canonV8 (if f2 y then y.1 else negV8 y.1) = y.1 := by
        have hy_pos : y.1 ∈ pos120V8 := List.mem_toFinset.mp (hs.1.1 y.2)
        have hym := pos120_spec.2.2.1 y.1 hy_pos
        split_ifs
        · exact if_pos hy_pos
        · rw [canonV8, if_neg hym.2.1]; cases y.1; simp [negV8]
      rw [hy_can, hcan f1] at hcy
      have hyx : y = ⟨x, hx⟩ := Subtype.ext hcy
      rw [hyx] at hy
      cases h1 : f1 ⟨x, hx⟩ <;> cases h2 : f2 ⟨x, hx⟩ <;> simp [h1, h2] at hy ⊢
      · exact False.elim (hxne hy)
      · exact False.elim (hxne hy.symm)
    · intro t ht
      rw [Finset.mem_filter] at ht
      have ht0 : t ∈ orthCliques 4 rlV8_p6.toFinset := ht.1
      rw [mem_orthCliques] at ht0
      let f : s → Bool := fun x => decide (x.1 ∈ t)
      refine ⟨f, Finset.mem_univ f, ?_⟩
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, _, rfl⟩
        have hxt_or : x.1 ∈ t ∨ negV8 x.1 ∈ t := by
          have hx_s : x.1 ∈ t.image canonV8 := ht.2.symm ▸ x.2
          obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx_s
          dsimp [canonV8] at hax
          split_ifs at hax with hap
          · left; rwa [← hax]
          · right; rw [← hax]; have hn : negV8 (negV8 a) = a := by cases a; simp [negV8]
            rwa [hn]
        dsimp [f]
        by_cases hxt : x.1 ∈ t
        · simp [hxt]
        · simp [hxt]; exact hxt_or.resolve_left hxt
      · intro hz
        have hzm := List.mem_toFinset.mp (ht0.1.1 hz)
        have hc_s : canonV8 z ∈ s := by rw [← ht.2]; exact Finset.mem_image_of_mem canonV8 hz
        refine ⟨⟨canonV8 z, hc_s⟩, Finset.mem_attach s _, ?_⟩
        dsimp [f, canonV8]
        by_cases hzp : z ∈ pos120V8
        · have hzt : z ∈ t := hz
          simp [hzp, hzt]
        · have hneg_pos : negV8 z ∈ pos120V8 := (pos120_spec.2.2.2 z hzm).resolve_left hzp
          have hne_neg : z ≠ negV8 z := fun h => hzp (h ▸ hneg_pos)
          have hneg_not : negV8 z ∉ t := fun hneg => by
            have ho := ht0.2 z hz (negV8 z) hneg hne_neg
            rw [orthV8_neg_right, rlV8_orth_irrefl z hzm] at ho
            cases ho
          simp only [hzp, ↓reduceIte, hneg_not, ↓reduceIte]
          cases z; simp [negV8]
  rw [hfib, Finset.sum_congr rfl h16, Finset.sum_const, smul_eq_mul, orth4_lines_card]

/-! ### Part 4: Tick's-frame monochromatic kinds, single-colour `d^c = 0`, and Run 1914 `C_4` Gram -/

private def y5DirectP6 (u : V8) : Fin 5 → ℤ
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private lemma y5DirectP6_eq (r : Vec8) (i : Fin 5) : y5DirectP6 (toV8 r) i = y5 r i := by
  have hc : ∀ j : Fin 8, (E8 *ᵥ c5Tick i) j =
      match i with
      | 0 => (![-1, 1, 4, -2, -3, 2, 2, -3] : Vec8) j
      | 1 => (![-1, 1, -1, -2, 2, 2, -3, 2] : Vec8) j
      | 2 => (![4, 1, -1, -2, 2, -3, 2, 2] : Vec8) j
      | 3 => (![-1, 1, -1, 3, -3, 2, -3, 2] : Vec8) j
      | 4 => (![-1, -4, -1, 3, 2, -3, 2, -3] : Vec8) j := by
    intro j; fin_cases i <;> fin_cases j <;> decide
  rw [y5, Physics.E8.Roof.pair]
  simp only [dotProduct, Fin.sum_univ_eight, hc]
  fin_cases i <;> simp [y5DirectP6, toV8] <;> ring

private def colWeightV8 (u : V8) : ℤ × ℤ × ℤ :=
  let y0 := y5DirectP6 u 0; let y1 := y5DirectP6 u 1; let y2 := y5DirectP6 u 2
  let s := y0 + y1 + y2
  (3 * y0 - s, 3 * y1 - s, 3 * y2 - s)

private def tickKindDirectP6 (u : V8) : TickKind :=
  let y0 := y5DirectP6 u 0; let y1 := y5DirectP6 u 1; let y2 := y5DirectP6 u 2
  let y3 := y5DirectP6 u 3; let y4 := y5DirectP6 u 4
  let f6 := -dotV8 u bDualV8
  let w0 := 3 * y0 - (y0 + y1 + y2)
  let w1 := 3 * y1 - (y0 + y1 + y2)
  let w2 := 3 * y2 - (y0 + y1 + y2)
  let wn := w0 * w0 + w1 * w1 + w2 * w2
  let at3 := (y3 - y4).natAbs
  if wn = 450 then .gluon
  else if at3 = 10 then .W
  else if (wn = 150) && (at3 = 5) && (f6.natAbs = 5) then .X
  else if (wn = 0) && (at3 = 0) && (f6 = 0) then .nuCSinglet
  else if wn = 150 then
    let is3b := (max w0 (max w1 w2) == 10)
    if !is3b && (at3 = 5) && (f6 = 1) then .Q
    else if is3b && (at3 = 5) && (f6 = -1) then .Qbar
    else if is3b && (at3 = 0) && (f6 = -4) then .uC
    else if !is3b && (at3 = 0) && (f6 = 4) then .uBar
    else if is3b && (at3 = 0) && (f6 = 2) then .dC
    else if !is3b && (at3 = 0) && (f6 = -2) then .dBar
    else .other
  else if wn = 0 then
    if (at3 = 5) && (f6 = -3) then .L
    else if (at3 = 5) && (f6 = 3) then .Lbar
    else if (at3 = 0) && (f6 = 6) then .eC
    else if (at3 = 0) && (f6 = -6) then .eBar
    else .other
  else .other

private lemma tickKindDirectP6_eq (r : Vec8) : tickKindDirectP6 (toV8 r) = tickKind r := by
  have hy : ∀ i : Fin 5, y5DirectP6 (toV8 r) i = y5 r i := y5DirectP6_eq r
  have hf : -dotV8 (toV8 r) bDualV8 = -daySum r := by rw [bDualV8_eq]
  unfold tickKindDirectP6 tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, hf]
  rfl

private def kindCount4 (k : TickKind) : ℕ :=
  countOrth4List (rlV8_p6.filter (fun u => tickKindDirectP6 u == k))

lemma mono_kind_counts :
    kindCount4 .dC = 450 ∧ kindCount4 .dBar = 450 ∧
    kindCount4 .Q = 60 ∧ kindCount4 .Qbar = 60 ∧
    kindCount4 .L = 30 ∧ kindCount4 .Lbar = 30 ∧
    kindCount4 .uC = 0 ∧ kindCount4 .uBar = 0 ∧
    kindCount4 .eC = 0 ∧ kindCount4 .eBar = 0 ∧
    kindCount4 .nuCSinglet = 0 ∧ kindCount4 .X = 0 ∧
    kindCount4 .gluon = 0 ∧ kindCount4 .W = 0 ∧
    kindCount4 .other = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Fixing `(tickKind, colourWeight, daySum, T3*10 = y5 3 - y5 4)`, NO family has `4`
    mutually orthogonal roots (so four generations of a single colour and charge are never
    mutually perpendicular). -/
lemma single_colour_charge_zero :
    rlV8_p6.all (fun r =>
      let fam := rlV8_p6.filter (fun u =>
        (tickKindDirectP6 u == tickKindDirectP6 r) &&
        (colWeightV8 u == colWeightV8 r) &&
        (dotV8 u bDualV8 == dotV8 r bDualV8) &&
        ((y5DirectP6 u 3 - y5DirectP6 u 4) == (y5DirectP6 r 3 - y5DirectP6 r 4)))
      countOrth4List fam == 0) = true := by
  decide +kernel

/-- Explicit Run 1914 `C_4 = s(-θ) s(α_8) s(α_7)` and its four fixed vectors `b_{i} = C_4^{-i} bDay`. -/
def reflE8Vec (v : Vec8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - v i * (E8 *ᵥ v) j

def c4Carrier : Mat8 :=
  reflE8Vec (-θ) * reflE8Vec (Pi.single 7 1) * reflE8Vec (Pi.single 6 1)

def c4CarrierInv : Mat8 :=
  reflE8Vec (Pi.single 6 1) * reflE8Vec (Pi.single 7 1) * reflE8Vec (-θ)

private def c4MatTab : Mat8 :=
  !![1, 0, 0, 0, 0, -2, 2, 0;
     0, 1, 0, 0, 0, -3, 3, 0;
     0, 0, 1, 0, 0, -4, 4, 0;
     0, 0, 0, 1, 0, -6, 6, 0;
     0, 0, 0, 0, 1, -5, 5, 0;
     0, 0, 0, 0, 0, -3, 4, 0;
     0, 0, 0, 0, 0, -2, 2, 1;
     0, 0, 0, 0, 0, -1, 1, 0]

private def c4InvTab : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     0, 1, 0, 0, 0, 0, 0, -3;
     0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6;
     0, 0, 0, 0, 1, 0, 0, -5;
     0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 1, 0, -3;
     0, 0, 0, 0, 0, 0, 1, -2]

private lemma c4Carrier_eq : c4Carrier = c4MatTab := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

private lemma c4CarrierInv_eq : c4CarrierInv = c4InvTab := by
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

def bCopy4 (i : Fin 4) : Vec8 :=
  (c4CarrierInv ^ i.1) *ᵥ bDay

def run1914Gram : Matrix (Fin 4) (Fin 4) ℤ :=
  !![30, 24, 22, 24;
     24, 30, 24, 22;
     22, 24, 30, 24;
     24, 22, 24, 30]

private def bCopy4V8 : Fin 4 → V8
  | 0 => toV8 bDay
  | 1 => toV8 (c4InvTab *ᵥ bDay)
  | 2 => toV8 (c4InvTab *ᵥ (c4InvTab *ᵥ bDay))
  | 3 => toV8 (c4InvTab *ᵥ (c4InvTab *ᵥ (c4InvTab *ᵥ bDay)))

private lemma bCopy4_eq (i : Fin 4) : toV8 (bCopy4 i) = bCopy4V8 i := by
  rw [bCopy4, c4CarrierInv_eq]
  fin_cases i <;> simp [bCopy4V8, pow_succ', Matrix.mulVec_mulVec]

lemma run1914_C4_gram :
    (c4Carrier ^ 4 = 1) ∧
    (∀ i j : Fin 4, pair (bCopy4 i) (bCopy4 j) = run1914Gram i j) := by
  refine ⟨?_, fun i j => ?_⟩
  · rw [c4Carrier_eq]; decide +kernel
  · have hp : ∀ a b : Vec8, pair a b = dotV8 (toV8 a) (mulE8V8 (toV8 b)) := by
      intro a b; rw [mulE8V8_eq, dotV8_toV8_p6]; rfl
    rw [hp, bCopy4_eq i, bCopy4_eq j]
    fin_cases i <;> fin_cases j <;> decide +kernel

/-- **Main theorem (`P6`, `CRY-1572`, `run 1914`):**
    1. Exact `122,850` perpendicular line 4-tuples (`1,965,600` signed root 4-tuples).
    2. Exact monochromatic tick's-frame kind perpendicular 4-tuple counts (`dC: 450`, `dBar: 450`,
       `Q: 60`, `Qbar: 60`, `L: 30`, `Lbar: 30`, others `0`).
    3. Every single `(tickKind, colourWeight, daySum, y5 3 - y5 4)` family has `0` perpendicular 4-tuples.
    4. Run 1914's `C_4` fixed vectors `bCopy4` have Gram `[30, 24, 22, 24]` (not perpendicular). -/
theorem perpendicular_fours :
    (orthCliques 4 pos120V8.toFinset).card = 122850 ∧
    (orthCliques 4 rlV8_p6.toFinset).card = 1965600 ∧
    (kindCount4 .dC = 450 ∧ kindCount4 .dBar = 450 ∧
     kindCount4 .Q = 60 ∧ kindCount4 .Qbar = 60 ∧
     kindCount4 .L = 30 ∧ kindCount4 .Lbar = 30 ∧
     kindCount4 .uC = 0 ∧ kindCount4 .uBar = 0 ∧
     kindCount4 .eC = 0 ∧ kindCount4 .eBar = 0 ∧
     kindCount4 .nuCSinglet = 0 ∧ kindCount4 .X = 0 ∧
     kindCount4 .gluon = 0 ∧ kindCount4 .W = 0 ∧
     kindCount4 .other = 0) ∧
    (∀ r ∈ rl,
      countOrth4List (rlV8_p6.filter (fun u =>
        (tickKindDirectP6 u == tickKind (r)) &&
        (colWeightV8 u == colWeightV8 (toV8 r)) &&
        (dotV8 u bDualV8 == daySum r) &&
        ((y5DirectP6 u 3 - y5DirectP6 u 4) == (y5 r 3 - y5 r 4)))) = 0) ∧
    (∀ i j : Fin 4, pair (bCopy4 i) (bCopy4 j) = run1914Gram i j) := by
  refine ⟨orth4_lines_card, orth4_roots_card, mono_kind_counts, fun r hr => ?_, run1914_C4_gram.2⟩
  have h1 := List.all_eq_true.mp single_colour_charge_zero (toV8 r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  rw [tickKindDirectP6_eq, bDualV8_eq, y5DirectP6_eq r 3, y5DirectP6_eq r 4] at h1
  exact beq_iff_eq.mp h1

end Physics.Particles.PerpendicularFours
